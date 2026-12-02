-- Prove2me | Theorems.hex_00.hex_4f.Thm_AesGcmDebianAll_gcm_finish_ok
-- name    : AesGcmDebianAll.gcm_finish_ok
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T04:07:04.861813+00:00
-- url     : https://prove2.me/theorems/004f1e5f-6fd1-4880-b87a-c42ba3e53d70
-- title:
--   CRYPTO_gcm128_finish checks the tag and returns to the keyed state, for every configuration
-- statement:
--   `CRYPTO_gcm128_finish(ctx, tag, len)` meets `gcmFinishSpec 4176 gcmRepAll` and `gcmFinishBadSpec 4176 gcmRepAll`: with a nonzero `tag` (owned or read-only) and $len \le 16$ it returns $0$ exactly when the $len$ bytes are the leading bytes of the tag block of the represented message; with a null `tag` or $len > 16$ it returns $-1$; in both cases the context then represents the keyed state. `publicOk` means: the name is an exported symbol of `opensslDebianAesGcmAllLib`, and for every CPU, every placement and hook table with `EnvOk`, the placed function meets the contract on the semantics with CPU features (total correctness, callee-saved registers and stack pointer restored, only the contract's footprint touched), with the library's read-only data lent to the call (bundle `AesGcmDebianAll_Spec`). The context representation is `gcmRepAll` (bundle `AesGcmDebianAll_GcmRep`), over every configuration `cfg` (AES implementation and GHASH implementation).
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, function CRYPTO_gcm128_finish of the compiled object libcrypto-lib-gcm128.o (Debian OpenSSL 3.5.9, arm64)

import Definitions.hex_19.hex_05.Def_AesGcmDebianAll_GcmRep

namespace AesGcmDebianAll

theorem gcm_finish_ok :
    publicOk "CRYPTO_gcm128_finish" (gcmFinishSpec 4176 gcmRepAll) ∧
    publicOk "CRYPTO_gcm128_finish" (gcmFinishBadSpec 4176 gcmRepAll) := by
  sorry

end AesGcmDebianAll
