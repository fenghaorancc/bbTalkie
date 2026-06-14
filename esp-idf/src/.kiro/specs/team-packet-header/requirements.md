# Requirements Document

## Introduction

bbTalkie 设备之间通过 ESP-NOW 广播互相收发语音、命令、文字和心跳。目前所有设备共用同一个广播信道，且接收端仅靠数据内容（`PING` / `CMD:` / `MSG:` / 其余当语音）来判断包类型，没有任何「分组」机制——同一区域内的所有设备会互相串扰、互相计入在线人数。

本功能为每个 ESP-NOW 包加上一个 **2 字节、编译期写死** 的包头（固定魔术字 + 车队号）。接收端校验包头，只处理本车队的包，其余一律丢弃，从而实现车队隔离。包头和车队号通过 `#define` 在编译期固定，运行时不可更改。

范围说明：
- 不需要兼容旧固件（所有设备都会重新烧录）。
- 不涉及加密（明确不需要保密性）。
- 不同信道（RF 隔离）作为后续独立步骤，本规格暂不实现。

## Requirements

### Requirement 1: 编译期可配置的 2 字节包头

**User Story:** 作为开发者，我希望用 `#define` 在编译期定义一个 2 字节包头（魔术字 + 车队号），这样给某个车队烧录固件时只改一处定义即可。

#### Acceptance Criteria

1. THE 系统 SHALL 通过 `#define` 定义一个固定魔术字字节，用于标识本应用的包。
2. THE 系统 SHALL 通过 `#define` 定义一个车队号字节（取值范围 0x00–0xFF）。
3. THE 包头 SHALL 恰好为 2 字节，由「魔术字字节 + 车队号字节」组成。
4. THE 车队号与包头 SHALL 仅在编译期确定，运行时不提供修改入口。

### Requirement 2: 所有发送的包带上包头

**User Story:** 作为设备，我希望发出的每一个 ESP-NOW 包都在最前面带上 2 字节包头，这样接收方能识别它属于哪个车队。

#### Acceptance Criteria

1. WHEN 设备发送任意 ESP-NOW 数据（语音帧、`CMD:`、`MSG:`、心跳）THE 系统 SHALL 在原始负载前加上 2 字节包头。
2. THE 系统 SHALL 保证加包头后单个 ESP-NOW 包不超过 ESP-NOW 单包最大长度限制。
3. WHILE 语音数据分片发送 THE 系统 SHALL 确保每一个实际发出的分片都带有包头。

### Requirement 3: 接收端校验并过滤

**User Story:** 作为设备，我希望只处理本车队的包，收到其它车队或非法的包就直接丢弃，这样不同车队互不干扰。

#### Acceptance Criteria

1. WHEN 收到 ESP-NOW 包 IF 包长度小于 2 字节 THEN THE 系统 SHALL 丢弃该包且不做任何后续处理。
2. WHEN 收到 ESP-NOW 包 IF 前 2 字节不等于本机包头（魔术字或车队号不匹配）THEN THE 系统 SHALL 丢弃该包且不做任何后续处理。
3. WHEN 收到 ESP-NOW 包 IF 前 2 字节与本机包头匹配 THEN THE 系统 SHALL 剥离包头，并对剩余负载按既有逻辑（心跳 / `CMD:` / `MSG:` / 语音）处理。
4. WHEN 收到不匹配的包 THE 系统 SHALL NOT 将其计入在线设备统计、SHALL NOT 触发「接收中」状态、SHALL NOT 送入音频解码队列。

### Requirement 4: 既有功能在加包头后保持正确

**User Story:** 作为用户，我希望加了车队隔离之后，语音对讲、命令动画、文字气泡、在线人数这些功能在同车队设备间依然正常工作。

#### Acceptance Criteria

1. WHEN 同车队设备间通信 THE 系统 SHALL 正常完成语音对讲。
2. WHEN 同车队设备间通信 THE 系统 SHALL 正常触发命令动画（`CMD:`）与文字气泡（`MSG:`）。
3. WHEN 同车队设备间通信 THE 系统 SHALL 正常统计在线设备数量（心跳）。
4. THE 包类型判定 SHALL 在剥离包头后的负载上进行，且不因包头存在而误判。

### Requirement 5: 信道隔离为后续步骤（非本期范围）

**User Story:** 作为开发者，我希望本期只做包头过滤，把信道隔离留到后续，以便先用最小改动验证车队隔离。

#### Acceptance Criteria

1. THE 本规格 SHALL NOT 改动 WiFi 信道设置。
2. THE 设计 SHOULD 预留后续按车队号推导信道的扩展空间（例如车队号同时可用于信道映射），但本期不实现。

## Glossary

- **包头 (Packet Header)**：每个 ESP-NOW 包最前面的 2 字节，由「魔术字字节 + 车队号字节」组成，用于车队识别与过滤。
- **魔术字 (Magic Byte)**：固定常量字节，用于标识该包属于 bbTalkie 应用，区分于信道上的其它无关流量。
- **车队号 (Team ID)**：1 字节标识，同一车队的设备取值相同；不同车队取值不同。编译期通过 `#define` 写死。
- **负载 (Payload)**：剥离 2 字节包头后剩余的原始数据，按既有协议判定为心跳 / `CMD:` / `MSG:` / 语音。
- **心跳 (PING)**：设备每秒广播一次的存在性信标，用于统计在线设备数量。
