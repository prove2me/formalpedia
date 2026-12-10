-- Prove2me | Theorems.hex_46.hex_66.Thm_AeadNoLeaksBoringssl_internalOkAll_err_state_free
-- name    : AeadNoLeaksBoringssl.internalOkAll_err_state_free
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-08T22:57:03.647023+00:00
-- url     : https://prove2.me/theorems/46666059-1dbb-5257-90c9-1558b9fdd5be
-- title:
--   err.cc, err_state_free — frees the error state and nothing else
-- statement:
--   `internalOkAll ChachaPolyBoringsslV2.errFreeSym (errFreeSpec (fr "err_state_free"))` (bundle [`AeadNoLeaksBoringssl_Spec`](https://prove2.me/theorems/46115906-24b3-58aa-9aee-f3e952d429b2)): for every CPU, environment and hooks with `EnvOk`, `err_state_free(state)` (frame 4,128 bytes), ghost $e$, entered with `state` $= e$ either `NULL` or an error state (`errState`: a 400-byte block whose entries' `data` and `to_free` pointers are `NULL`) and the allocator's pool, returns with the pool alone and the trace grown by allocator events that, replayed from the block $(e, 400)$ (no block for `NULL`), leave no block: it frees the state, and any other `free` it makes (of the `NULL` pointers `to_free` and the entries' `data`) frees no block.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/err/err.cc (err_state_free)

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec

open AeadNoLeaksBoringssl

theorem AeadNoLeaksBoringssl.internalOkAll_err_state_free :
    internalOkAll ChachaPolyBoringsslV2.errFreeSym (errFreeSpec (fr "err_state_free")) := by
  sorry
