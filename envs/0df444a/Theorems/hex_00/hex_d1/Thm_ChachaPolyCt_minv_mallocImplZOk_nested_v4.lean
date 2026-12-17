-- Prove2me | Theorems.hex_00.hex_d1.Thm_ChachaPolyCt_minv_mallocImplZOk_nested_v4
-- name    : ChachaPolyCt.minv_mallocImplZOk_nested_v4
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-15T02:28:06.589992+00:00
-- url     : https://prove2.me/theorems/00d140ad-7fd5-5d46-97b3-2fd8f9ed22c5
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, heap — __libc_malloc_impl over MInv_v4, entered from malloc, calloc or realloc
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission. This is the contract of `__libc_malloc_impl` (`0x100c75c`; `malloc` branches to it) over the third-edition representation `MInv_v4` (bundle `Def_ChachaPolyCt_MInv_v4`), with `heapStackNeed - 256` stack bytes required, so that it applies both where `malloc` enters it and where `calloc` (after pushing a 48-byte frame) and `realloc` (after pushing an 80-byte frame) call `__libc_malloc_impl` within their own `heapStackNeed` bytes.
--
--   **Statement.** For every kernel `k` with `KernelOk k` and every environment `env`: `CtCall` at `0x100c75c`, with return addresses `returnSites mallocAddr ++ returnSites reallocAddr ++ [0x100cf8c]`. The precondition is `HeapCallPre MInv_v4 env p` with stack need `heapStackNeed - 256`: `MInv_v4` holds, the caller's secret memory lies in live blocks or `env.others`, `x0` and `x30` are public, the stack has `heapStackNeed - 256` read-write bytes below `sp` above `p.stackLo`, all in `env.others`. In addition `x0 = req`, `1 ≤ req ≤ R`, and the request's physical, mapping and byte costs are within the credits. Two such entry states that agree outside the caller's secrets both return without fault, with constant-time equivalent traces, and at the return agree outside `heapSecOut`. Each run satisfies `HeapCallPost` and returns a `FreshBlock` `ptr` of `req` bytes, and `MInvZ_v4` holds with the block appended, the request's costs spent, and `ZeroFresh` for `ptr` and `req`.
--
--   It is what the proofs of `malloc`, `calloc`, `realloc(NULL, req)` and `realloc` over `MInv_v4` call.
--
--   Fourth edition of `ChachaPolyCt.minv_mallocImplZOk_nested_v3`: the representation `MInv_v4` (bundle `Def_ChachaPolyCt_MInv_v4`) adds `AvailNotLazy`. Without it the allocating statements over `MInv_v3` can fail: a `meta_area` page not yet carved may be marked lazily freed, and such a page is not writable.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), musl mallocng's __libc_malloc_impl as a constant-time call over MInv_v4 with fresh blocks zero, with 256 bytes less stack than heapStackNeed (a step of the proof of ChachaPolyCt.exists_heapOk_v2)

import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4

open ChachaPolyCt

theorem ChachaPolyCt.minv_mallocImplZOk_nested_v4 :
    ∀ k, KernelOk k → ∀ env,
      Arm64Ct.CtCall ImageLoaded EnvOk EnvKept
        (returnSites mallocAddr ++ returnSites reallocAddr ++ [0x100cf8c#64]) InMain
        (kernelProgram k) 0x100c75c#64
        (fun (p : HeapArgs) s => (MInv_v4 env p.L p.R p.b p.n p.t s ∧
          (∀ a, p.sec.mem a → InLive p.L a ∨ env.others a) ∧ ¬ p.sec.regs 0 ∧ ¬ p.sec.regs 30 ∧
          StackOk p.stackLo (heapStackNeed - 256) s ∧ ∀ a, stackBelow p.stackLo s.sp a → env.others a) ∧ s.regs.read 0 = BitVec.ofNat 64 p.req ∧
          1 ≤ p.req ∧ p.req ≤ p.R ∧ mallocPhysCost p.req ≤ p.b ∧
          mapCountCost p.req ≤ p.n ∧ mapByteCost p.req ≤ p.t)
        (fun p => p.sec) (fun p s₀ _ => heapSecOut p s₀)
        (fun p s₀ s => HeapCallPost env p.L p.stackLo (fun _ => False) (fun _ => False) s₀ s ∧
          let ptr := s.regs.read 0
          FreshBlock env.others p.L s.mem ptr p.req ∧
          MInvZ_v4 env (p.L ++ [(ptr, p.req)]) p.R (p.b - mallocPhysCost p.req)
            (p.n - mapCountCost p.req) (p.t - mapByteCost p.req) ptr p.req s) := by
  sorry
