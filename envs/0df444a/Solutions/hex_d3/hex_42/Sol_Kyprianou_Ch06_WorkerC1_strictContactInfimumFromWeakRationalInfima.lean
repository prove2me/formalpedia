-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.strictContactInfimumFromWeakRationalInfima
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:47:25.78713+00:00
-- url     : https://prove2.me/submissions/20d809ba-4dc0-4002-8057-b040d7f70618

import Mathlib
open Set
open scoped NNReal
set_option autoImplicit false
theorem solution
    (C : Set NNReal) (a : WithTop NNReal) :
    sInf ((fun r : NNReal => (r : WithTop NNReal)) '' {r | a < (r : WithTop NNReal) ∧ r ∈ C}) =
    ⨅ q : ℚ≥0, if a < ((q : NNReal) : WithTop NNReal) then
      sInf ((fun r : NNReal => (r : WithTop NNReal)) '' {r | (q : NNReal) ≤ r ∧ r ∈ C})
      else ⊤ := by
  classical
  apply le_antisymm
  · apply le_iInf
    intro q
    split_ifs with hq
    · apply le_sInf
      rintro _ ⟨r,⟨hr,hC⟩,rfl⟩
      exact sInf_le ⟨r,⟨hq.trans_le (WithTop.coe_le_coe.mpr hr),hC⟩,rfl⟩
    · exact le_top
  · apply le_sInf
    rintro _ ⟨r,⟨hr,hC⟩,rfl⟩
    have ha : a ≠ ⊤ := ne_of_lt (hr.trans_le le_top)
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp ha
    have hur : u < r := WithTop.coe_lt_coe.mp (hu.trans_lt hr)
    obtain ⟨q,hq0,huq,hqr⟩ := (NNReal.lt_iff_exists_rat_btwn u r).mp hur
    let v : ℚ≥0 := ⟨q,hq0⟩
    have hv : (v : NNReal) = Real.toNNReal (q : Real) := by
      apply NNReal.eq
      change (q : Real) = (Real.toNNReal (q : Real) : Real)
      exact (Real.coe_toNNReal (q : Real) (Rat.cast_nonneg.mpr hq0)).symm
    have hAV : a < ((v : NNReal) : WithTop NNReal) := by
      rw [← hu,hv]
      exact WithTop.coe_lt_coe.mpr huq
    refine (iInf_le _ v).trans ?_
    rw [if_pos hAV]
    exact sInf_le ⟨r,⟨by rw [hv]; exact hqr.le,hC⟩,rfl⟩
