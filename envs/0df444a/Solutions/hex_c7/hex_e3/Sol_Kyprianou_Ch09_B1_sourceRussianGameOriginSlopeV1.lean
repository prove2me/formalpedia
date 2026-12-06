-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianGameOriginSlopeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:41:04.28126+00:00
-- url     : https://prove2.me/submissions/bef25cc2-a544-4847-b9a6-7da31ae9db01

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
open Set Filter MeasureTheory Topology
open Kyprianou.Ch09.B1

/-- At any positive barrier strictly below the first Russian gap crossing,
the candidate's right derivative at the origin is the strictly positive
scale gap there. -/
theorem solution (q z : ℝ) (W : ℝ → ℝ)
    (hz : 0 < z) (hzT : z < russianThreshold q W) (hW : ContinuousOn W (Ici 0)) :
    let v := fun x : ℝ => Real.exp x * scaleZ q W (z-x)
    DifferentiableWithinAt ℝ v (Ici 0) 0 ∧
      derivWithin v (Ici 0) 0 = scaleZ q W z - q*W z ∧
      0 < derivWithin v (Ici 0) 0 := by
  intro v
  have hGap : q*W z < scaleZ q W z := by
    apply lt_of_not_ge
    intro h
    have hm : z ∈ {y : ℝ | 0 ≤ y ∧ scaleZ q W y ≤ q*W y} := ⟨hz.le,h⟩
    have hB : BddBelow {y : ℝ | 0 ≤ y ∧ scaleZ q W y ≤ q*W y} :=
      ⟨0, fun _ hw => hw.1⟩
    exact (not_le_of_gt hzT) (csInf_le hB hm)
  let Wc := fun y => W (max y 0)
  have hc : Continuous Wc :=
    hW.comp_continuous (continuous_id.max continuous_const) (fun y => le_max_right y 0)
  have hp : HasDerivAt (fun x => ∫ y in (0:ℝ)..x, Wc y) (W z) z := by
    have h := intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable 0 z) (hc.stronglyMeasurableAtFilter volume (𝓝 z)) hc.continuousAt
    simpa only [Wc,max_eq_left hz.le] using h
  have hArg : HasDerivAt (fun y : ℝ => z-y) (-1) 0 := by
    simpa only [id_eq] using (hasDerivAt_id (0:ℝ)).const_sub z
  have hZ : HasDerivAt (fun y => scaleZ q W (z-y)) (-(q*W z)) 0 := by
    have hp' : HasDerivAt (fun x => ∫ y in (0:ℝ)..x, Wc y) (W z)
        ((fun y : ℝ => z-y) 0) := by simpa only [sub_zero] using hp
    have h := ((hp'.comp 0 hArg).const_mul q).add_const 1
    have he : (fun y => scaleZ q W (z-y)) =ᶠ[𝓝 (0:ℝ)]
        (fun y => q*(∫ s in (0:ℝ)..(z-y), Wc s)+1) := by
      filter_upwards [Iio_mem_nhds hz] with y hy
      have hn : 0 ≤ z-y := sub_nonneg.mpr hy.le
      have hi : (∫ s in (0:ℝ)..(z-y), W s) = (∫ s in (0:ℝ)..(z-y), Wc s) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hn]
        intro s hs
        simp only [Wc,max_eq_left hs.1]
      simp only [scaleZ,max_eq_left hn,hi,add_comm]
    have hl : HasDerivAt (fun y => q*(∫ s in (0:ℝ)..(z-y), Wc s)+1)
        (-(q*W z)) 0 := by
      simpa only [Function.comp_def,mul_neg_one,mul_neg,mul_one,one_mul] using h
    exact hl.congr_of_eventuallyEq he
  have hv : HasDerivAt v (scaleZ q W z - q*W z) 0 := by
    have h := (Real.hasDerivAt_exp 0).fun_mul hZ
    simpa [v,sub_eq_add_neg,add_comm] using h
  have huv : UniqueDiffWithinAt ℝ (Ici (0:ℝ)) 0 := uniqueDiffWithinAt_Ici _
  have hd : HasDerivWithinAt v (scaleZ q W z-q*W z) (Ici 0) 0 := hv.hasDerivWithinAt
  exact ⟨hd.differentiableWithinAt, hd.derivWithin huv, by
    rw [hd.derivWithin huv]
    exact sub_pos.mpr hGap⟩
