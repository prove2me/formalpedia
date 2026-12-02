-- Prove2me | Theorems.hex_2c.hex_75.Thm_AesGcmDebianAll_publicOk_armv8_cpuid_probe
-- name    : AesGcmDebianAll.publicOk_armv8_cpuid_probe
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T00:06:09.409842+00:00
-- url     : https://prove2.me/theorems/2c753351-4334-59d9-8c5b-37c9fe0c1073
-- title:
--   arm64cpuid.pl, _armv8_cpuid_probe — returns MIDR_EL1 on a CPU whose kernel emulates the read
-- statement:
--   Total correctness of the exported function `_armv8_cpuid_probe()` in Debian's AArch64 object code of OpenSSL's `arm64cpuid.pl`, under the contract `cpuidProbeSpec`, `publicOk` (bundle `AesGcmDebianAll_Spec`): on the semantics with CPU features (`Arm64.V2.isa`), for every CPU reporting `HWCAP_CPUID`, every placement of `opensslDebianAesGcmAllLib` and every hook table with `EnvOk`, at the function's address, for every frame and every entry state satisfying the precondition, with every byte the precondition owns or reads below $2^{48}$ (`UserSpace.Spec.within`), execution terminates and returns with the stack pointer and the callee-saved registers restored, the frame untouched and the postcondition holding, the library's read-only data objects lent and handed back unchanged. On a CPU without these features the statement asserts nothing.
--   - **Before:** `cpu` reports `HWCAP_CPUID` (`Arm64.V2.Hwcap.CPUID`). No memory, no stack.
--   - **After:** `x0` $=$ `cpu.midr`, the value Linux's emulation of an EL0 read of `MIDR_EL1` returns.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), crypto/arm64cpuid.pl lines 123–129 (_armv8_cpuid_probe)

import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec

namespace AesGcmDebianAll

theorem publicOk_armv8_cpuid_probe :
    publicOk "_armv8_cpuid_probe" cpuidProbeSpec := by
  sorry

end AesGcmDebianAll
