-- Prove2me | Theorems.hex_0c.hex_0d.Thm_AeadNoLeaksBoringssl_publicOkAll_queries
-- name    : AeadNoLeaksBoringssl.publicOkAll_queries
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-08T22:57:53.531105+00:00
-- url     : https://prove2.me/theorems/0c0db975-01d2-59d9-a23a-ae03812076d0
-- title:
--   aead.h, the queries — allocate nothing, except get_iv and tag_len creating the error state
-- statement:
--   For each AEAD $k$ (`Kind.chacha`, `Kind.xchacha`), eight contracts under `publicOkAll` (bundle [`AeadNoLeaksBoringssl_Spec`](https://prove2.me/theorems/46115906-24b3-58aa-9aee-f3e952d429b2)), each an export at any address:
--   - $k$'s getter, `EVP_aead_chacha20_poly1305` or `EVP_aead_xchacha20_poly1305` (`getAeadSpec`): returns $k$'s method table, the trace unchanged.
--   - `EVP_AEAD_key_length`, `EVP_AEAD_nonce_length`, `EVP_AEAD_max_overhead`, `EVP_AEAD_max_tag_len` on $k$'s table (`aeadQuerySpec`): the trace unchanged.
--   - `EVP_AEAD_CTX_aead` (`ctxAeadSpec`): reads the 576 bytes of a context (owned or read-only) and gives them back, the trace unchanged.
--   - `EVP_AEAD_CTX_get_iv` (`ctxGetIvSpec`, frame 4,272 bytes) on a context initialised for $k$: it pushes an error (neither AEAD has an IV to return), so it returns with the context unchanged and the log clause of `ERR_put_error` (`libAfter … .create`: the library's blocks grow at most by the array and the error state, with an error state when the threads interface is reliable and there is room; the log replays exactly), or the process ends for lack of memory, only without room for the error state.
--   - `EVP_AEAD_CTX_tag_len` (`ctxTagLenSpec`, frame 4,288 bytes) on a context initialised for $k$: it writes the 8 bytes at `out_tag_len` and returns with the library's blocks grown at most by the array and the error state (`.grow`: an error may be pushed) and the log replaying exactly; or the process ends for lack of memory, only without room for the error state.
--
--   The values returned are stated by the ChaCha20-Poly1305 mission.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), include/openssl/aead.h (EVP_aead_chacha20_poly1305, EVP_aead_xchacha20_poly1305, EVP_AEAD_key_length, EVP_AEAD_nonce_length, EVP_AEAD_max_overhead, EVP_AEAD_max_tag_len, EVP_AEAD_CTX_aead, EVP_AEAD_CTX_get_iv, EVP_AEAD_CTX_tag_len)

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec

open AeadNoLeaksBoringssl

theorem AeadNoLeaksBoringssl.publicOkAll_queries :
    ∀ k : ChachaPolyBoringsslV2.Kind,
      publicOkAll (match k with | .chacha => "EVP_aead_chacha20_poly1305" | .xchacha => "EVP_aead_xchacha20_poly1305")
        (getAeadSpec k) ∧
      publicOkAll "EVP_AEAD_key_length" (aeadQuerySpec k) ∧
      publicOkAll "EVP_AEAD_nonce_length" (aeadQuerySpec k) ∧
      publicOkAll "EVP_AEAD_max_overhead" (aeadQuerySpec k) ∧
      publicOkAll "EVP_AEAD_max_tag_len" (aeadQuerySpec k) ∧
      publicOkAll "EVP_AEAD_CTX_aead" ctxAeadSpec ∧
      publicOkAll "EVP_AEAD_CTX_get_iv" (ctxGetIvSpec (fr "EVP_AEAD_CTX_get_iv") repC k) ∧
      publicOkAll "EVP_AEAD_CTX_tag_len" (ctxTagLenSpec (fr "EVP_AEAD_CTX_tag_len") repC k) := by
  sorry
