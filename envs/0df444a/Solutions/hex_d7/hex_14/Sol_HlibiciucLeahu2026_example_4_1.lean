-- Prove2me | solution 1 for HlibiciucLeahu2026.example_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T18:11:50.335196+00:00
-- url     : https://prove2.me/submissions/66ef59d3-4db0-445f-bc63-de7c285a2a74

import Definitions.hex_e0.hex_b4.Def_HlibiciucLeahu2026_Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open HlibiciucLeahu2026

theorem solution (α β : ℝ) (hα : 0 < α) (_hβ : 0 < β) (x : ℝ) :
    Real.log (logLogistic α β (Real.exp x) / (1 - logLogistic α β (Real.exp x))) =
      β * x - β * Real.log α := by
  have ht : 0 < Real.exp x := Real.exp_pos x
  have hr : 0 < α / Real.exp x := div_pos hα ht
  let q := (α/Real.exp x)^β
  have hq : 0 < q := Real.rpow_pos_of_pos hr _
  have hh : 1+(q:ℝ) ≠ 0 := (add_pos zero_lt_one hq).ne'
  have ho : (1/(1+q))/(1-1/(1+q)) = q⁻¹ := by
    have hn : (1:ℝ) - 1/(1+q) ≠ 0 := by
      rw [show (1:ℝ) - 1/(1+q) = q/(1+q) by field_simp <;> ring]
      exact div_ne_zero hq.ne' hh
    field_simp [hq.ne',hh,hn] <;> ring
  change Real.log ((1/(1+q))/(1-1/(1+q))) = _
  rw [ho, Real.log_inv]
  unfold q
  rw [Real.log_rpow hr, Real.log_div hα.ne' ht.ne', Real.log_exp]
  ring
