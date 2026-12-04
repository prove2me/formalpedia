-- Prove2me | Theorems.hex_0d.hex_b5.Thm_ChachaPolyBoringssl_goalOk_chacha20_xchacha20_poly1305_v2
-- name    : ChachaPolyBoringssl.goalOk_chacha20_xchacha20_poly1305_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T15:28:11.2839+00:00
-- url     : https://prove2.me/theorems/0db51ec4-4950-549e-95d9-f2f6ad88e5cf
-- title:
--   BoringSSL's ChaCha20-Poly1305 and XChaCha20-Poly1305 EVP_AEAD API on AArch64 — every public function meets its aead.h contract, computing RFC 8439 and AEAD_XChaCha20_Poly1305
-- statement:
--   `GoalOk` (bundle `ChachaPolyBoringssl_AeadSpecV2`): `NonVacuous` (some CPU, environment and hooks satisfy `EnvOk`, with a reliable C library, `env.reliable = true`, that can succeed: `LibcWorks`) and there is one representation `Rep : LibRep` of the library state (an environment and an error state `ErrQ`, `none` while the thread has none and `some` of its error queue once it exists, to a separation-logic assertion) with `InitOk Rep` (for every environment, the all-zero load image of the writable data objects, together with the C library's capacity for one more thread-specific data key `T.keyFree`, entails `Rep env none`), `ApiOk .chacha Rep` and `ApiOk .xchacha Rep`. The representation is the same for both AEADs, so the contracts chain across them: a program may call the functions of either AEAD and the error-queue readers in any order, the library state passing from one call to the next. For each AEAD $k$, `ApiOk k Rep` says that its 23 public functions meet their contracts with `Rep` as the library state and the frames of `fr`:
--   - under `publicOkAll` (any address): $k$'s getter, `EVP_aead_chacha20_poly1305` or `EVP_aead_xchacha20_poly1305` (`getAeadSpec`), `EVP_AEAD_key_length`, `EVP_AEAD_nonce_length`, `EVP_AEAD_max_overhead`, `EVP_AEAD_max_tag_len` (`aeadQuerySpec`: 32, the nonce length 12 or 24, 16, 16), `EVP_AEAD_CTX_zero`, `EVP_AEAD_CTX_new`, `EVP_AEAD_CTX_free`, `EVP_AEAD_CTX_init`, `EVP_AEAD_CTX_init_with_direction`, `EVP_AEAD_CTX_cleanup`, `EVP_AEAD_CTX_aead`, `EVP_AEAD_CTX_get_iv`, `EVP_AEAD_CTX_tag_len`, `ERR_get_error`, `ERR_clear_error`;
--   - under `publicOk` (every byte the precondition owns or reads below $2^{48}$): `EVP_AEAD_CTX_seal`, `EVP_AEAD_CTX_open`, `EVP_AEAD_CTX_seal_scatter`, `EVP_AEAD_CTX_open_gather`, `EVP_AEAD_CTX_sealv`, `EVP_AEAD_CTX_openv`, `EVP_AEAD_CTX_openv_detached`.
--
--   Each judgment says that the function is an export and that, for every CPU, environment and hooks with `EnvOk`, from every entry state meeting its precondition, it returns with its postcondition, the stack pointer and callee-saved registers restored and the frame untouched (or, where the contract allows, which is only on a path that allocates, the process ends for lack of memory). Since every judgment quantifies over environments whose C library is reliable and those whose is not, each contract holds both under any C library meeting the shared contracts and, without the branches only a failing C library reaches (the thread still without an error state after a push, `ERR_get_error` or `ERR_clear_error`, the pushed error then dropped; `ERR_R_MALLOC_FAILURE` from `EVP_AEAD_CTX_new` or `EVP_AEAD_CTX_openv`), under a reliable one. The contracts are those of the milestones on the queries, the life cycle, the seal and open families and the error queue, with `Rep` in place of `repC`: on success the outputs are RFC 8439's ciphertext and tag (`aeadEncrypt`), for XChaCha20-Poly1305 AEAD_XChaCha20_Poly1305's (`xaeadEncrypt`: RFC 8439's AEAD under the subkey `hchacha20 key nonce[0..16)` with the nonce of four zero bytes and `nonce[16..24)`), or the decryption of a ciphertext whose tag matches, with the error state unchanged; on every failure the error code is pushed (`Pushed`: onto the queue, or into a new error state holding just it, or, only with a C library that is not reliable, dropped when there is no error state), which `ERR_get_error` returns oldest first, and the seal and open functions leave zero in the outputs the header names.
--
--   `aead.h`: “EVP_aead_chacha20_poly1305 is the AEAD built from ChaCha20 and Poly1305 as described in RFC 8439.”; “EVP_aead_xchacha20_poly1305 is ChaCha20-Poly1305 with an extended nonce that makes random generation of nonces safe.”; “AEAD couples confidentiality and integrity in a single primitive. AEAD algorithms take a key and then can seal and open individual messages. Each message has a unique, per-message nonce and, optionally, additional data which is authenticated but not included in the ciphertext.”
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), include/openssl/aead.h (the EVP_AEAD API with EVP_aead_chacha20_poly1305 and EVP_aead_xchacha20_poly1305)

import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2

open ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem ChachaPolyBoringssl.goalOk_chacha20_xchacha20_poly1305_v2 :
    GoalOk := by
  sorry
