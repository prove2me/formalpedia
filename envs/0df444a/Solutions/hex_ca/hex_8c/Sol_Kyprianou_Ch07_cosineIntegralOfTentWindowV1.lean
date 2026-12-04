-- Prove2me | solution 1 for Kyprianou.Ch07.cosineIntegralOfTentWindowV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T18:41:01.100927+00:00
-- url     : https://prove2.me/submissions/d81d806d-b16d-4dcd-aa2f-9413ffed12b3

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic
open Set MeasureTheory Filter
open scoped Topology
set_option autoImplicit false
theorem solution (a x : ℝ) (ha : 0 ≤ a) :
    (∫ t in Icc (-a) a, (a - |t|) * Real.cos (t*x)) =
      if x = 0 then a^2 else 2*(1-Real.cos (a*x))/x^2 := by
  let f (t : ℝ) := (a - |t|) * Real.cos (t*x)
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have heven (t : ℝ) : f (-t) = f t := by simp [f,neg_mul,Real.cos_neg]
  have he : (∫ t in Icc (-a) a, f t) = 2 * ∫ t in (0:ℝ)..a, f t := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -a ≤ a),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable (-a) 0) (hf.intervalIntegrable 0 a)]
    have hh := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := a) f
    simpa [heven,two_mul] using congrArg (fun y => y + ∫ t in (0:ℝ)..a, f t) hh.symm
  have hf' : (∫ t in (0:ℝ)..a, f t) = ∫ t in (0:ℝ)..a, (a-t)*Real.cos (t*x) := by
    rw [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le ha]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    simp [f,abs_of_nonneg ht.1.le]
  change (∫ t in Icc (-a) a, f t) = _
  rw [he,hf']
  by_cases h : x=0
  · simp only [h,if_true,mul_zero,Real.cos_zero,mul_one]
    have hd (t : ℝ) : HasDerivAt (fun z : ℝ => a*z-z^2/2) (a-t) t := by
      convert ((hasDerivAt_id t).const_mul a).sub (((hasDerivAt_id t).pow 2).div_const 2) using 1 <;> first | rfl | (funext z; rfl) | simp [id] | ring
    have hp := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((continuous_const.sub continuous_id).intervalIntegrable 0 a)
    rw [hp]
    ring
  · simp only [if_neg h]
    let H (t : ℝ) := (a-t)*Real.sin (t*x)/x - Real.cos (t*x)/x^2
    have hd (t : ℝ) : HasDerivAt H ((a-t)*Real.cos (t*x)) t := by
      have htx := (hasDerivAt_id t).mul_const x
      have hat : HasDerivAt (fun t : ℝ => a-t) (-1) t :=
        by convert (hasDerivAt_const t a).sub (hasDerivAt_id t) using 1 <;> first | rfl | ring
      have hh := ((hat.mul htx.sin).div_const x).sub (htx.cos.div_const (x^2))
      convert hh using 1 <;> first | rfl | (funext z; rfl) | (simp only [id_eq] <;> field_simp [h] <;> ring)
    have hI : (∫ t in (0:ℝ)..a, (a-t)*Real.cos (t*x)) = H a - H 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      exact ((continuous_const.sub continuous_id).mul
        (Real.continuous_cos.comp (continuous_id.mul continuous_const))).intervalIntegrable _ _
    rw [hI]
    simp [H]
    ring
