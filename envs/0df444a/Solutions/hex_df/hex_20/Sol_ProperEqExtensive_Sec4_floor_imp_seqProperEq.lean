-- Prove2me | solution 1 for ProperEqExtensive.Sec4.floor_imp_seqProperEq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T13:20:27.658336+00:00
-- url     : https://prove2.me/submissions/3c55993e-e3ea-4434-97e1-a0a2d9274988

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec4

open ProperEqExtensive

theorem floor_imp_seqProperEq' (Γ : EFG) (ε ε' : ℝ) (hε : 0 < ε) (hεε' : ε ≤ ε')
    (x : Γ.Profile) (hx : Γ.IsEpsSeqProperEqFloor ε x) : Γ.IsEpsSeqProperEq ε' x := by
  intro i
  obtain ⟨h1, h2, h3⟩ := hx i
  refine ⟨h1, fun σ => lt_of_lt_of_le (by positivity) (h2 σ), fun σ σ' hlt => ?_⟩
  have hnn : 0 ≤ x i σ' := h1.2.2 σ'
  calc x i σ ≤ ε * x i σ' := h3 σ σ' hlt
    _ ≤ ε' * x i σ' := mul_le_mul_of_nonneg_right hεε' hnn

end ProperEqExtensive.Sec4

open ProperEqExtensive in
theorem solution (Γ : EFG) (ε ε' : ℝ) (hε : 0 < ε) (hεε' : ε ≤ ε')
    (x : Γ.Profile) (hx : Γ.IsEpsSeqProperEqFloor ε x) : Γ.IsEpsSeqProperEq ε' x :=
  ProperEqExtensive.Sec4.floor_imp_seqProperEq' Γ ε ε' hε hεε' x hx
