-- Prove2me | solution 1 for Kyprianou.Ch05.twoMarkExponentialCrossingIntervalV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:20:12.050449+00:00
-- url     : https://prove2.me/submissions/0f128ba7-3335-469e-b379-c74a6a54c50c

import Theorems.hex_79.hex_8b.Thm_Kyprianou_Ch05_positiveLaplaceIcoIntervalV1
import Mathlib
open MeasureTheory Set Filter Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- Two-mark exponential integral over the crossing interval. -/
theorem solution (q beta gamma v z : Real) (hgq : gamma < q) (hv : 0 ≤ v) (hz : 0 < z) :
    (∫⁻ x in Ioi (0 : Real), if 0 ≤ v ∧ v ≤ x ∧ x < v+z then
      ENNReal.ofReal (Real.exp (-q*x-beta*v-gamma*(v+z-x))) else 0) =
      ENNReal.ofReal (Real.exp (-(q+beta)*v)) *
        ENNReal.ofReal ((Real.exp (-gamma*z)-Real.exp (-q*z))/(q-gamma)) := by
  classical
  let f : Real → ENNReal := fun x =>
    ENNReal.ofReal (Real.exp (-q*x-beta*v-gamma*(v+z-x)))
  have h : (fun x : Real => if 0 ≤ v ∧ v ≤ x ∧ x < v+z then f x else 0) =
      (Ico v (v+z)).indicator f := by
    funext x
    by_cases hx : x ∈ Ico v (v+z)
    · rw [if_pos ⟨hv,hx.1,hx.2⟩,indicator_of_mem hx]
    · rw [if_neg (fun h => hx ⟨h.2.1,h.2.2⟩),indicator_of_notMem hx]
  change (∫⁻ x in Ioi (0 : Real), _) = _
  rw [h,lintegral_indicator measurableSet_Ico,Measure.restrict_restrict measurableSet_Ico]
  have hs : (Ico v (v+z) ∩ Ioi 0 : Set Real) =ᵐ[(volume : Measure Real)] Ico v (v+z) := by
    filter_upwards [Ioo_ae_eq_Ico (μ := (volume : Measure Real)) (a := v) (b := v+z)] with x hx
    apply propext
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h,hv.trans_lt (show x ∈ Ioo v (v+z) from (Iff.of_eq hx).mpr h).1⟩
  rw [Measure.restrict_congr_set hs]
  have he (x : Real) : f x =
      ENNReal.ofReal (Real.exp (-beta*v-gamma*(v+z))) *
      ENNReal.ofReal (Real.exp (-(q-gamma)*x)) := by
    dsimp [f]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  rw [lintegral_const_mul _ (by fun_prop),positiveLaplaceIcoIntervalV1
    (q-gamma) v (v+z) (sub_pos.mpr hgq) (le_add_of_nonneg_right hz.le)]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  rw [← mul_div_assoc,← mul_div_assoc]
  congr 1
  rw [mul_sub,mul_sub,← Real.exp_add,← Real.exp_add,← Real.exp_add,← Real.exp_add]
  congr 1 <;> congr 1 <;> ring
