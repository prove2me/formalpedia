-- Prove2me | Theorems.hex_1b.hex_ff.Thm_AesGcmDebianAll_publicOk_ossl_gcm_setiv_of_gcm128_setiv
-- name    : AesGcmDebianAll.publicOk_ossl_gcm_setiv_of_gcm128_setiv
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T01:41:21.725193+00:00
-- url     : https://prove2.me/theorems/1bff7a9d-6a40-54ab-b005-5c09543cdded
-- title:
--   If CRYPTO_gcm128_setiv meets its contract for a representation Rep, so does ossl_gcm_setiv, on every CPU
-- statement:
--   For every representation `Rep` of `GCM128_CONTEXT`: if `CRYPTO_gcm128_setiv` meets `gcmSetivSpec 160 Rep` then `ossl_gcm_setiv(ctx, iv, ivlen)` meets `provSetivSpec 176 (provRepOf Rep)`: on a CPU reporting FP and Advanced SIMD, from a context whose engine represents a state $st$ and an IV of $ivlen$ bytes with $8\,ivlen < 2^{64}$ (176-byte stack frame), it returns 1 with the engine representing $\langle st.key, \mathrm{some}\ iv, [\,], \mathrm{none}\rangle$. `publicOk` means: the name is an exported symbol of `opensslDebianAesGcmAllLib`, and for every CPU, every placement and hook table with `EnvOk`, the placed function meets the contract on the semantics with CPU features (total correctness, callee-saved registers and stack pointer restored, only the contract's footprint touched), with the library's data lent to the call (bundle `AesGcmDebianAll_Spec`). `provRepOf Rep` represents the provider's engine bytes by `Rep` at offset 248, the AES key schedule of the key at offset 704 and a counter-mode routine pointer at offset 696, for some configuration the CPU runs. A step of the goal `AesGcmDebianAll.allCpuOk`.
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, function ossl_gcm_setiv of the compiled object libcommon-lib-ciphercommon_gcm_hw.o

import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec

namespace AesGcmDebianAll

theorem publicOk_ossl_gcm_setiv_of_gcm128_setiv (Rep : GcmRep)
    (hsetiv : publicOk "CRYPTO_gcm128_setiv" (gcmSetivSpec 160 Rep)) :
    publicOk "ossl_gcm_setiv" (provSetivSpec 176 (provRepOf Rep)) := by
  sorry

end AesGcmDebianAll
