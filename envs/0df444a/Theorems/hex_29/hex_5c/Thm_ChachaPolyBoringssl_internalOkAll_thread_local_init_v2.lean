-- Prove2me | Theorems.hex_29.hex_5c.Thm_ChachaPolyBoringssl_internalOkAll_thread_local_init_v2
-- name    : ChachaPolyBoringssl.internalOkAll_thread_local_init_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T15:26:28.91145+00:00
-- url     : https://prove2.me/theorems/295c4356-c42a-5d5e-9939-47dc37702dbd
-- title:
--   thread_pthread.cc, thread_local_init — creates the thread-local key, or records that it could not
-- statement:
--   Total correctness of the static `thread_local_init()` of `crypto/thread_pthread.cc` (symbol `tliSym`), not exported, under `internalOkAll` with `tliSpec` and a stack frame of 4,112 bytes (bundle `ChachaPolyBoringssl_AeadSpecV2`): for every CPU, environment and hooks with `EnvOk`, from every entry state meeting the precondition, at any address, it returns with the postcondition, the stack pointer and callee-saved registers restored and the frame untouched. No arguments and no ghost.
--   - **Before:** `onceP env`: the 4 bytes of `g_thread_local_key_created` and the 4 bytes of `g_thread_local_key`, owned, of any content, and the C library's capacity for one more key (`T.keyFree`).
--   - **After:** `onceQ`: either `g_thread_local_key_created` $= 1$ and `g_thread_local_key` holds a key $k$ of the threads interface created with the destructor `thread_local_destructor` (at `addr pl tldSym`) and the value `NULL` for the calling thread (`T.tsd k d 0`); or, only when the C library is not reliable (`env.reliable` false), `g_thread_local_key_created` $= 0$, the key's 4 bytes unspecified and `T.keyFree` kept.
--
--   `onceP env` and `onceQ env` are the effect the `pthread_once` hook contract assumes of this routine (`onceHookSpec env`, part of `EnvOk`). With a reliable C library, whose `pthread_key_create` returns 0 (`keyCreateFreeNoFailSpec`), the contract admits only the first outcome: the key is created.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/thread_pthread.cc (thread_local_init)

import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2

open ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem ChachaPolyBoringssl.internalOkAll_thread_local_init_v2 :
    internalOkAll tliSym (tliSpec (fr "thread_local_init")) := by
  sorry
