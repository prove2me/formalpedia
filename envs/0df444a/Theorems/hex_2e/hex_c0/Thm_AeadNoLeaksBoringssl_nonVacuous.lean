-- Prove2me | Theorems.hex_2e.hex_c0.Thm_AeadNoLeaksBoringssl_nonVacuous
-- name    : AeadNoLeaksBoringssl.nonVacuous
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-08T22:58:37.42285+00:00
-- url     : https://prove2.me/theorems/2ec050e8-17ef-51a6-8a73-6f8d4d3add71
-- title:
--   Non-vacuity — a CPU, a placement of the library and a working C library with room to allocate meet every hook contract together
-- statement:
--   `NonVacuous` (bundle `AeadNoLeaksBoringssl_Spec`): there exist a CPU, an environment (a placement of the library, an allocator with an allocation log, a threads interface with a capacity for new keys, the address of `errno` and the flag `reliable`) with `env.reliable = true`, and a hook table `externs` with `EnvOk cpu env externs`, the hypothesis of every contract of the mission, and `LibcWorks env externs`. The same CPU and hooks then also satisfy `EnvOk` for that environment with `reliable` false, which asks less. `EnvOk` is the conjunction of: the CPU reports FP and Advanced SIMD (`CpuOk`); `lib.Placeable env.pl`; `Link.PlacedLib.LinkOk lib env.pl externs`; `OPENSSL_memory_alloc` and `OPENSSL_memory_free` undefined; 40-byte mutexes; `HooksOk` (`malloc`, `calloc`, `free` meeting bundle `Libc_AllocLog`'s contracts for the environment's allocator, and every other hook, `memset`, `memmove`, `__errno_location`, `pthread_once` with the routine `thread_local_init`'s effect, `pthread_key_create`, `pthread_getspecific`, `pthread_setspecific`, `pthread_mutex_lock`, `pthread_mutex_unlock`, meeting its shared contract and leaving the trace unchanged); and `ReliableHooks` (`pthread_key_create`, `pthread_setspecific` and `pthread_mutex_lock` return 0).
--
--   `LibcWorks env externs`: after any log of at most 1,024 events, a request fits when it and the log's allocations total at most 65,536 bytes; `malloc(584)` can return a non-`NULL` block on an empty log; `pthread_key_create` can return 0; `pthread_setspecific` can set a key's value from `NULL` to a nonzero value and return 0; `pthread_mutex_lock` can return 0 (each from some state meeting the hook's precondition, `HookCanSucceed`).
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), the hypotheses of every contract of the mission hold together

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec

open AeadNoLeaksBoringssl

theorem AeadNoLeaksBoringssl.nonVacuous :
    NonVacuous := by
  sorry
