-- Prove2me | solution 1 for Kyprianou.Ch05.dynkinLampertiReferenceRectangleV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T19:11:50.900139+00:00
-- url     : https://prove2.me/submissions/2a79b5d4-1b10-4cd9-91bb-9cfa200a73bd

import Theorems.hex_f3.hex_06.Thm_Kyprianou_Ch05_stablePassageKernelDensityV1
import Theorems.hex_01.hex_a5.Thm_Kyprianou_Ch05_scaledTailRectangleKernelV1
import Theorems.hex_8e.hex_45.Thm_Kyprianou_Ch05_stableReferenceLevyTailV1
import Mathlib
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05
/-- The reference density rectangle equals the stable potential-tail kernel. -/
theorem solution (alpha a b c : Real) (ha : 0 < alpha) (hα : alpha < 1)
    (hA : 0 < a) (hB : 0 < b) (hbc : b < c) (hc : c < 1) :
    ((((volume.restrict (Ioi (0 : Real))).prod
      (volume.restrict (Ioc (0 : Real) 1))).withDensity
      (fun p : Real × Real => ENNReal.ofReal (dynkinLampertiDensity alpha p.1 p.2))) (Ioi a ×ˢ Ico b c)).toReal =
      ∫ z in Ioc (1-c) (1-b), (1+a-z)^(-alpha)/Real.Gamma (1-alpha) ∂((volume.restrict (Ioi (0 : Real))).withDensity
      (fun z : Real => ENNReal.ofReal (z^(alpha-1)/Real.Gamma alpha))) := by
  let R := ((volume.restrict (Ioi (0 : Real))).withDensity
      (fun z : Real => ENNReal.ofReal (z^(alpha-1)/Real.Gamma alpha)))
  let L := ((volume.restrict (Ioi (0 : Real))).withDensity
      (fun z : Real => ENNReal.ofReal (z^(-1-alpha)/(-Real.Gamma (-alpha)))))
  let D := (((volume.restrict (Ioi (0 : Real))).prod
      (volume.restrict (Ioc (0 : Real) 1))).withDensity
      (fun p : Real × Real => ENNReal.ofReal (dynkinLampertiDensity alpha p.1 p.2)))
  have hA0 : Ioi a ⊆ Ioi (0 : Real) := Ioi_subset_Ioi hA.le
  have hB0 : Ico b c ⊆ Ioc (0 : Real) 1 := fun _ h =>
    ⟨hB.trans_le h.1,h.2.le.trans hc.le⟩
  have hD : D (Ioi a ×ˢ Ico b c) = jumpPotentialKernel R L 1 (Ioi a) (Ico b c) := by
    unfold D
    rw [withDensity_apply _ (measurableSet_Ioi.prod measurableSet_Ico),
      ← Measure.prod_restrict]
    rw [Measure.restrict_restrict_of_subset hA0,Measure.restrict_restrict_of_subset hB0]
    have hm : Measurable (fun p : Real × Real =>
        ENNReal.ofReal (dynkinLampertiDensity alpha p.1 p.2)) := by
      unfold dynkinLampertiDensity
      fun_prop
    rw [lintegral_prod _ hm.aemeasurable]
    symm
    simpa only [R,L,dynkinLampertiDensity,show -alpha-1 = -1-alpha by ring] using
      stablePassageKernelDensityV1 alpha 1 ha hα zero_lt_one (Ioi a) (Ico b c)
        measurableSet_Ioi measurableSet_Ico hA0 hB0
  rw [hD,show jumpPotentialKernel R L 1 (Ioi a) (Ico b c) =
      ∫⁻ z in Ioc (1-c) (1-b), L (Ioi (1+a-z)) ∂(R) by
    simpa only [mul_one] using
      scaledTailRectangleKernelV1 R L 1 a b c zero_lt_one hA hB hbc hc]
  change _ = ∫ z in Ioc (1-c) (1-b), _ ∂(R)
  have hn : 0 ≤ᵐ[R.restrict (Ioc (1-c) (1-b))]
      (fun z => (1+a-z)^(-alpha)/Real.Gamma (1-alpha)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact div_nonneg (Real.rpow_nonneg (by linarith [hz.2]) _)
      (Real.Gamma_pos_of_pos (by linarith)).le
  have hcont : ContinuousOn (fun z : Real => (1+a-z)^(-alpha)/Real.Gamma (1-alpha))
      (Ioc (1-c) (1-b)) := by
    apply ContinuousOn.div_const
    apply (continuous_const.sub continuous_id).continuousOn.rpow_const
    intro z hz
    left
    change 1+a-z ≠ 0
    linarith [hz.2]
  rw [integral_eq_lintegral_of_nonneg_ae hn (hcont.aestronglyMeasurable measurableSet_Ioc)]
  congr 1
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro z hz
  exact stableReferenceLevyTailV1 alpha (1+a-z) ha hα (by linarith [hz.2])
