-- Prove2me | Theorems.hex_1d.hex_22.Thm_ChachaPolyCt_minv_mallocImplOk_v2
-- name    : ChachaPolyCt.minv_mallocImplOk_v2
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-14T12:33:32.988744+00:00
-- url     : https://prove2.me/theorems/1d22f722-f048-59ec-a43f-9217d66ec831
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, heap — __libc_malloc_impl as a constant-time call over MInv_v2
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission: musl 1.2.5 mallocng's `__libc_malloc_impl` (at `0x100c75c` in the driver) meets the `malloc` contract of `HeapOk_v2` for the concrete representation `MInv_v2` (bundle `Def_ChachaPolyCt_MInv_v2`), entered from any of the driver's calls to `malloc` or `realloc` or from `realloc`'s own call at `0x100cf88`.
--
--   **Statement.** For every kernel `k` with `KernelOk k` and every environment `env`: `CtCall` at `0x100c75c`, with return addresses `returnSites mallocAddr ++ returnSites reallocAddr ++ [0x100cf8c]`, with precondition `HeapCallPre MInv_v2 env p` (the representation holds, the caller's secret memory lies in live blocks or `env.others`, `x0` and `x30` are public, and the stack clauses hold), `x0 = req`, `1 ≤ req ≤ R` and the request's physical, mapping and byte costs within the credits. Two such entry states that agree outside the caller's secrets both return without fault, with constant-time equivalent traces, and at the return agree outside `heapSecOut`. Each run satisfies `HeapCallPost`, returns a `FreshBlock` of `req` bytes, and `MInv_v2` holds again with the block appended and each credit reduced by the request's cost.
--
--   `malloc` (`b __libc_malloc_impl`) and `realloc(NULL, req)` (a tail branch to it) reduce to this statement, and `realloc` moves a block through it.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), musl mallocng's __libc_malloc_impl as a constant-time call over the representation MInv_v2 (a step of the proof of ChachaPolyCt.exists_heapOk_v2)

import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2

open ChachaPolyCt

theorem ChachaPolyCt.minv_mallocImplOk_v2 :
    ∀ k, KernelOk k → ∀ env,
      Arm64Ct.CtCall ImageLoaded EnvOk EnvKept
        (returnSites mallocAddr ++ returnSites reallocAddr ++ [0x100cf8c#64]) InMain
        (kernelProgram k) 0x100c75c#64
        (fun (p : HeapArgs) s => HeapCallPre MInv_v2 env p s ∧ s.regs.read 0 = BitVec.ofNat 64 p.req ∧
          1 ≤ p.req ∧ p.req ≤ p.R ∧ mallocPhysCost p.req ≤ p.b ∧
          mapCountCost p.req ≤ p.n ∧ mapByteCost p.req ≤ p.t)
        (fun p => p.sec) (fun p s₀ _ => heapSecOut p s₀)
        (fun p s₀ s => HeapCallPost env p.L p.stackLo (fun _ => False) (fun _ => False) s₀ s ∧
          let ptr := s.regs.read 0
          FreshBlock env.others p.L s.mem ptr p.req ∧
          MInv_v2 env (p.L ++ [(ptr, p.req)]) p.R (p.b - mallocPhysCost p.req)
            (p.n - mapCountCost p.req) (p.t - mapByteCost p.req) s) := by
  sorry
