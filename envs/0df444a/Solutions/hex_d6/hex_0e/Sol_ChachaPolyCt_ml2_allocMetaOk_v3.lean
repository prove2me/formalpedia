-- Prove2me | solution 1 for ChachaPolyCt.ml2_allocMetaOk_v3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:05:31.927814+00:00
-- url     : https://prove2.me/submissions/45a488b1-e28b-47eb-970f-7d39f6277d4b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_d8.hex_a1.Thm_ChachaPolyCt_ml2_allocMetaOk_v4

open ChachaPolyCt

theorem solution :
    ∀ k, Arm64Ct.KernelOk k → ∀ env,
      Arm64Ct.CtCallOut ImageLoaded EnvOk EnvKept [0x100c0bc#64, 0x100c9a0#64] InMain
        (Arm64Ct.kernelProgram k) 0x100bb2c#64
        (fun (p : MArgs) s =>
          Mng.StateInv p.st ∧ AvailNotLazy s p.st ∧ MBody env p.L p.st p.rs p.fl s ∧ MSecPre env p s ∧
          StackOk p.stackLo allocMetaStack s ∧
          (metaShort p.st 1 = true →
            8192 ≤ s.physMemAvail ∧ 8192 ≤ p.B ∧ nextReserveBytes p.st ≤ p.B ∧
            VaRoom s.mem 1 p.B))
        (fun p => p.sec) (fun p _ s₀ _ => mSecOut p (fun i => i = 0#5) s₀)
        (fun p (w : MOut) s₀ s =>
          MCallPost env p.L p.st p.rs p.fl p.stackLo s₀ s ∧
          let m := s.regs.read 0
          Mng.StateInv w.st ∧ AvailNotLazy s w.st ∧ MBody env p.L w.st w.rs (p.fl ++ [m]) s ∧
          MGrow p.st w.st p.rs w.rs (p.fl ++ [m]) s₀ s ∧
          MapGrowth s₀.mem s.mem (if metaShort p.st 1 then 1 else 0) p.B ∧
          AllocMetaSame p.st w.st ∧
          U64At s.mem m 0#64 ∧ U64At s.mem (m + 8#64) 0#64 ∧
          ∀ a, InMRegion w.st w.rs a → InMRegion p.st p.rs a ∨ s₀.mem.perm a = none) := by
  intro k hk env
  obtain ⟨hR, hN⟩ := ChachaPolyCt.ml2_allocMetaOk_v4 k hk env
  refine ⟨fun p s₁ s₂ a1 a2 a3 a4 a5 a6 a7 a8 a9 => ?_, hN⟩
  obtain ⟨h1, h2⟩ := hR p s₁ s₂ a1 a2 a3 a4 a5 a6 a7 a8 a9
  refine ⟨h1, fun s₁' s₂' tr₁ tr₂ r1 r2 => ?_⟩
  obtain ⟨e1, e2, e3, w, e4, ⟨k1, d1, q1⟩, ⟨k2, d2, q2⟩⟩ := h2 s₁' s₂' tr₁ tr₂ r1 r2
  exact ⟨e1, e2, e3, w, e4, ⟨k1, d1, q1.1, q1.2.1, q1.2.2.1, q1.2.2.2.1, q1.2.2.2.2.1,
    q1.2.2.2.2.2.1, q1.2.2.2.2.2.2.1, q1.2.2.2.2.2.2.2.1, q1.2.2.2.2.2.2.2.2.1,
    q1.2.2.2.2.2.2.2.2.2.1⟩, ⟨k2, d2, q2.1, q2.2.1, q2.2.2.1, q2.2.2.2.1, q2.2.2.2.2.1,
    q2.2.2.2.2.2.1, q2.2.2.2.2.2.2.1, q2.2.2.2.2.2.2.2.1, q2.2.2.2.2.2.2.2.2.1,
    q2.2.2.2.2.2.2.2.2.2.1⟩⟩
