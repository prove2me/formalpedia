-- Prove2me | Theorems.hex_3b.hex_64.Thm_AesGcmDebianAll_internalOk_gcm_ghash_4bit
-- name    : AesGcmDebianAll.internalOk_gcm_ghash_4bit
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T00:22:13.612555+00:00
-- url     : https://prove2.me/theorems/3b646143-c8e8-51c3-be91-386a718607fd
-- title:
--   gcm128.c, gcm_ghash_4bit — continues GHASH over whole blocks with the 4-bit table
-- statement:
--   Total correctness of the `static` function `gcm_ghash_4bit(Xi, Htable, inp, len)` (`x0`–`x3`; symbol `gcm_ghash_4bit [libcrypto_lib_gcm128]`) in Debian's AArch64 object code of OpenSSL's `gcm128.c`, under the contract `ghash4Spec`, `internalOk` (bundle `AesGcmDebianAll_Spec`): on the semantics with CPU features (`Arm64.V2.isa`), for every CPU, every placement of `opensslDebianAesGcmAllLib` and every hook table with `EnvOk`, at the function's address, for every frame and every entry state satisfying the precondition, with every byte the precondition owns or reads below $2^{48}$ (`UserSpace.Spec.within`), execution terminates and returns with the stack pointer and the callee-saved registers restored, the frame untouched and the postcondition holding, the library's read-only data objects lent and handed back unchanged. Ghost $(roH, roI, H, xi, m)$.
--   - **Before:** the 16-byte accumulator $xi$ owned at `Xi`; `htable4 H` at `Htable` and the `len` bytes $m$ at `inp` (each owned or read-only); `len` a nonzero multiple of 16. No stack.
--   - **After:** `ghashFrom H xi m` at `Xi`: $Y_0 = xi$, $Y_i = (Y_{i-1} \oplus M_i) \bullet H$ over the blocks $M_i$ of $m$; the table and $m$ handed back.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), crypto/modes/gcm128.c lines 246–325 (gcm_ghash_4bit)

import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec

namespace AesGcmDebianAll

theorem internalOk_gcm_ghash_4bit :
    internalOk "gcm_ghash_4bit [libcrypto_lib_gcm128]" (fun _ _ => ghash4Spec) := by
  sorry

end AesGcmDebianAll
