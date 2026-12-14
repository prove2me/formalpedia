-- Prove2me | Theorems.hex_23.hex_ce.Thm_ChachaPolyCt_minv_reallocOk
-- name    : ChachaPolyCt.minv_reallocOk
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-14T10:46:51.240773+00:00
-- url     : https://prove2.me/theorems/23cef4b7-171e-591d-9c69-1fcd80d13627
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, heap — realloc(ptr, req) as a constant-time call over MInv
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission: musl 1.2.5 mallocng's realloc(ptr, req) in the driver meets the `realloc` contract of `HeapOk_v2` for the concrete representation `MInv` (bundle `Def_ChachaPolyCt_MInv`).
--
--   **Statement.** For every kernel `k` with `KernelOk k`, `HeapReallocOk (kernelProgram k) MInv`: for every environment `env`, a `CtCall` whose precondition is `HeapCallPre MInv env p` (the representation holds, the caller's secret memory lies in live blocks or `env.others`, `x0` and `x30` are public, and the stack clauses hold) with the clause's own argument and credit conditions. Two such entry states that agree outside the caller's secrets both return without fault, with constant-time equivalent traces, and at the return agree outside `heapSecOut` (the caller's secrets, the caller-saved registers except `x0`, and the stack below the entry `sp`); each run satisfies `HeapCallPost` and the clause's postcondition. The call at `reallocAddr` with `x0` the live block `e` at index `idx` (holding no secret), a public `x1 = req`, `1 ≤ req ≤ R`, the request's physical and byte costs and its mapping cost plus 4 within the credits returns a `FreshBlock` of `req` bytes (off the other live blocks) holding the old block's first `min e.2 req` bytes; the old block's bytes may change and it is released, and `MInv` holds again with `e` removed, the new block appended, the request's costs spent and `e`'s refunded.
--
--   With `ChachaPolyCt.minv_init`, `ChachaPolyCt.minv_frame` and its five siblings, it gives each `ChachaPolyCt.heapReach_<call>Ok_v2`.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), musl mallocng's realloc(ptr, req) as a constant-time call over the representation MInv (a step of the proof of ChachaPolyCt.exists_heapOk_v2)

import Definitions.hex_af.hex_4e.Def_ChachaPolyCt_MInv

open ChachaPolyCt

theorem ChachaPolyCt.minv_reallocOk :
    ∀ k, KernelOk k → HeapReallocOk (kernelProgram k) MInv := by
  sorry
