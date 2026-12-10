-- Prove2me | solution 1 for Mata2024.Bridges.uniformCharacteristicBoundAtGenerator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:00:35.349972+00:00
-- url     : https://prove2.me/submissions/b65d8d15-9004-46a8-915e-272a084c5219

import Mathlib
open Set Filter Complex
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (c : ℂ) (B : ℝ)
    (h : ∀ t : ℝ≥0, ‖Complex.exp (((t:ℝ):ℂ)*c)-1‖ ≤ B*(t:ℝ)) :
    ‖c‖ ≤ B := by
  let f (t : ℝ) := Complex.exp ((t:ℂ)*c)
  have hd : HasDerivAt f c 0 := by
    simpa only [f,ofRealCLM_apply,ofReal_zero,ofReal_one,zero_mul,exp_zero,one_mul] using
      ((ofRealCLM.hasDerivAt (x:=(0:ℝ))).mul_const c).cexp
  have H := (hasDerivWithinAt_iff_tendsto_slope' (s:=Ioi (0:ℝ)) (by simp)).mp hd.hasDerivWithinAt
  apply le_of_tendsto H.norm
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with t ht
  have ht' : 0<t := ht
  have h₀ := h t.toNNReal
  rw [Real.coe_toNNReal _ ht'.le] at h₀
  rw [slope_def_module,sub_zero,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos ht']
  have he : f t-f 0=Complex.exp ((t:ℂ)*c)-1 := by simp [f]
  rw [he,inv_mul_eq_div,div_le_iff₀ ht']
  exact h₀
