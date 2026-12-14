-- Prove2me | solution 1 for OracleDistill.lemma_32
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:34:27.454469+00:00
-- url     : https://prove2.me/submissions/e4743612-7f67-4351-b23b-85800fa84191

import Mathlib
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy

open OracleDistill

theorem solution (α : ℝ) (h0 : 0 < α) (h1 : α < 1 / 2) :
    α ^ 2 / 2 < H2 α - α - H2 (2 * α) / 2 := by
  let f (x : ℝ) := H2 x - x - H2 (2 * x) / 2 - x ^ 2 / 2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have dH (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
      HasDerivAt H2 ((Real.log (1 - p) - Real.log p) / Real.log 2) p := by
    rw [← Real.deriv_binEntropy]
    exact (Real.differentiableAt_binEntropy hp.ne' hp'.ne).hasDerivAt.div_const _
  have hmono : StrictMonoOn f (Set.Icc 0 (1 / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (by unfold f H2; fun_prop)
    rw [interior_Icc]
    intro x hx
    obtain ⟨hx, hx'⟩ := hx
    have ha : 0 < 1 - x := by linarith
    have hb : 0 < 1 - 2 * x := by linarith
    have hd : HasDerivAt f
        ((Real.log (1 - x) - Real.log (1 - 2 * x)) / Real.log 2 - x) x := by
      have dx := hasDerivAt_id' x
      have d2 := (dH (2 * x) (by positivity) (by linarith)).comp x (dx.const_mul 2)
      convert! (((dH x hx (by linarith)).sub dx).sub (d2.div_const 2)).sub
        ((dx.pow 2).div_const 2) using 1
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx.ne']
      field_simp
      ring
    rw [hd.deriv, sub_pos, lt_div_iff₀ hlog]
    have hratio : (1 - 2 * x) / (1 - x) < 1 - x := by
      rw [div_lt_iff₀ ha]
      nlinarith [sq_pos_of_pos hx]
    have hbound := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at hbound
    have htwo : Real.log 2 ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_of_le_one_right hx.le htwo).trans_lt (by linarith)
  have hf : f 0 < f α := hmono ⟨le_rfl, by norm_num⟩ ⟨h0.le, h1.le⟩ h0
  rw [show f 0 = 0 by simp [f, H2]] at hf
  exact sub_pos.mp hf
