-- Prove2me | Theorems.hex_42.hex_d3.Thm_AeadNoLeaksBoringssl_internalOkAll_OPENSSL_malloc_free_v2
-- name    : AeadNoLeaksBoringssl.internalOkAll_OPENSSL_malloc_free_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-09T15:07:27.937165+00:00
-- url     : https://prove2.me/theorems/42d3078b-0d2d-5f94-afae-19ecce4bf93b
-- title:
--   mem.h, OPENSSL_malloc and OPENSSL_free — the block handed to the caller and freed again
-- statement:
--   `internalOkAllV2 "OPENSSL_malloc" (opensslMallocSpec (fr "OPENSSL_malloc") repC)` and `internalOkAllV2 "OPENSSL_free" (opensslFreeSpec (fr "OPENSSL_free") repC)` (bundle [`AeadNoLeaksBoringssl_SpecV2`](https://prove2.me/theorems/010cabc0-d9b3-5aab-9ed5-5f006aa8f683), contracts of bundle [`AeadNoLeaksBoringssl_Spec`](https://prove2.me/theorems/46115906-24b3-58aa-9aee-f3e952d429b2)): for every CPU, environment and hooks with `EnvOkV2` (`EnvOk`, and no GOT access to an undefined weak reference relaxed), from every entry state meeting the precondition, at any address, each returns with its postcondition, the stack pointer and callee-saved registers restored and the frame untouched. The library state is the concrete thread-local layer `repC` with the blocks `o` the library holds for the thread.
--
--   `OPENSSL_malloc(n)` (frame 4,288 bytes), ghost `o`:
--   - **Before:** `libState repC env o` with the pool after the entry trace's log.
--   - **After, $p \ne$ `NULL`:** an `OPENSSL_malloc` block at $p$ (`opensslBlock`: the `malloc` block of $n + 8$ bytes at $p - 8$, holding $n$ in its first 8 bytes) and $n$ owned bytes at $p$, below $2^{48}$; the library's blocks unchanged; the trace grown by allocator events that, replayed from `o`'s blocks, leave `o`'s blocks and the block $(p - 8, n + 8)$ handed to the caller (`libAfter … .keep o [] [(p - 8, n + 8)]`).
--   - **After, `NULL`:** only when $n + 8 \ge 2^{64}$ or a request for $n + 8$ bytes does not fit; the library's blocks grow as by a lookup of the error state (`.create`: `ERR_R_MALLOC_FAILURE` is pushed, so with a reliable threads interface and room for what the error state lacks the thread then has one), the log accounted for with nothing handed out.
--   - **Or** the process ends for lack of memory, only when $n + 8 < 2^{64}$ and the request for $n + 8$ bytes does not fit, or when $n + 8 \ge 2^{64}$ (`OPENSSL_malloc` then pushes its error without calling `malloc`) and what creating the error state requests (`o.missing`) does not fit.
--
--   `OPENSSL_free(p)` (frame 4,128 bytes), ghost `(o, p, n)`: entered with $p$ `NULL`, or with an `OPENSSL_malloc` block of $n$ bytes at $p$ and its bytes, which the caller hands in; it returns with the library's blocks unchanged and the trace grown by allocator events that, replayed from `o`'s blocks and the handed-in block $(p - 8, n + 8)$ (none for `NULL`), leave exactly `o`'s blocks.
--
--   The header says `OPENSSL_free` zeroes the memory first; the freed bytes are left unstated here (clearing is not in this mission's scope).
--
--   Second edition. The first statement, `internalOkAll_OPENSSL_malloc_free` (https://prove2.me/theorems/812f91d4-37da-5a66-91fc-aac696b57c43), is Disproved: `EnvOk` admitted a placement relaxing `OPENSSL_free`'s GOT load of the undefined weak reference `OPENSSL_memory_free` (text offset 10028) to the symbol's address, which is nonzero, so `OPENSSL_free` returned without freeing. In a link an undefined weak reference has the value 0; `EnvOkV2` keeps the model's GOT access to it unrelaxed, so the code reads the GOT slot, which holds 0 (`WeakGotUnrelaxed`).
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), include/openssl/mem.h and crypto/mem.cc (OPENSSL_malloc, OPENSSL_free)

import Definitions.hex_01.hex_0c.Def_AeadNoLeaksBoringssl_SpecV2

open AeadNoLeaksBoringssl

theorem AeadNoLeaksBoringssl.internalOkAll_OPENSSL_malloc_free_v2 :
    internalOkAllV2 "OPENSSL_malloc" (opensslMallocSpec (fr "OPENSSL_malloc") repC) ∧
      internalOkAllV2 "OPENSSL_free" (opensslFreeSpec (fr "OPENSSL_free") repC) := by
  sorry
