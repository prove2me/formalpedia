-- Prove2me | Theorems.hex_3f.hex_13.Thm_AesGcmDebianCt_fnOk_CRYPTO_memcmp
-- name    : AesGcmDebianCt.fnOk_CRYPTO_memcmp
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T00:50:53.832406+00:00
-- url     : https://prove2.me/theorems/3f13d438-0ee3-4b1f-8517-2207b332372e
-- title:
--   Debian OpenSSL's AArch64 CRYPTO_memcmp meets the shared contract for a constant-time comparison (returns, 0 iff equal)
-- statement:
--   For every placement $pl$ of `AesGcmDebianCt.opensslDebianAesGcmCtLib` (eight objects of Debian's OpenSSL 3.5.9-1~deb13u1 `libcrypto.a` for arm64, one text block, bundle `AesGcmDebianCt_PlacedObj`; the last is `arm64cpuid.o`, which holds `CRYPTO_memcmp`) and every hook table $X$ with `AesGcmDebianCt.EnvOk pl X`, the placed program satisfies `Arm64.subroutine_ok` at the address of `CRYPTO_memcmp` for both of DeepMind's comparison contracts of bundle `Musl_ExternHooks`: `VerifiedLibraries.Musl.cryptoBcmpSpec` (both byte strings owned) and `cryptoBcmpROSpec` (both read-only).
--
--   Each contract is a `cExtern` contract: from an entry state with `x0 = p`, `x1 = q`, `x2` the common length $n$ of the byte strings $bs$ at $p$ and $cs$ at $q$, following the calling convention, the function returns (total correctness: the run reaches the return to `x30` with the stack pointer restored and the callee-saved registers kept), with $w_0 = 0$ exactly when $bs = cs$ and both strings unchanged, and may use the 4096 bytes below the stack pointer. This discharges, for the library's own code, the hook assumption `AesGcmDebian.MemcmpOk` (a `CRYPTO_memcmp` hook meeting `cryptoBcmpSpec`) of the companion functional mission, whose library does not contain `arm64cpuid.o`, and the termination of `CRYPTO_memcmp` that the constant-time milestone `AesGcmDebianCt.ctPublicCallOk_CRYPTO_memcmp` does not assert.
--
--   Executed on the semantics before stating (mission repo `checks/MemcmpFn.lean`, 978 cases: lengths 0 to 64 and 100, equal strings and strings differing at the first, a middle, the last or every byte, owned and read-only).
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, CRYPTO_memcmp of crypto/arm64cpuid.pl (OpenSSL 3.5.9), as Debian assembles it in arm64cpuid.o, meets the contracts cryptoBcmpSpec and cryptoBcmpROSpec of bundle Musl_ExternHooks (returns, 0 in w0 iff the byte strings agree), which the companion functional mission assumes of its CRYPTO_memcmp hook

import Definitions.hex_ff.hex_d5.Def_AesGcmDebianCt_Spec

namespace AesGcmDebianCt

open Arm64 Arm64.Obj

theorem fnOk_CRYPTO_memcmp :
    ∀ (pl : Placement) (externs : String → Option (State → State)), EnvOk pl externs →
      subroutine_ok (lib.program pl externs) (lib.fnAddr pl "CRYPTO_memcmp")
          VerifiedLibraries.Musl.cryptoBcmpSpec ∧
        subroutine_ok (lib.program pl externs) (lib.fnAddr pl "CRYPTO_memcmp")
          VerifiedLibraries.Musl.cryptoBcmpROSpec := by
  sorry

end AesGcmDebianCt
