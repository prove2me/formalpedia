-- Prove2me | solution 1 for SoberonConvexBody.volumeIoiPow_three_radialSlice
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:49:19.930347+00:00
-- url     : https://prove2.me/submissions/fbc2ac38-3045-4905-8d75-1a9df8abdfa1

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
import Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Theorems.hex_78.hex_0c.Thm_SoberonConvexBody_radialMeasure_zero
import Theorems.hex_26.hex_3c.Thm_SoberonConvexBody_SphereGeometry_coordinateReflection_apply
import Theorems.hex_b6.hex_be.Thm_SoberonConvexBody_SphereGeometry_signChange_apply
import Theorems.hex_87.hex_93.Thm_SoberonConvexBody_SphereGeometry_sphere_coordinateReflection_apply
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
import Theorems.hex_a2.hex_ca.Thm_SoberonConvexBody_Tensors_coordinateVector_apply
import Theorems.hex_77.hex_cb.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_left
import Theorems.hex_65.hex_26.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_right
import Theorems.hex_0d.hex_51.Thm_SoberonConvexBody_Tensors_norm_coordinateVector
import Theorems.hex_b0.hex_e1.Thm_SoberonConvexBody_Walsh4_abs_char
import Theorems.hex_4d.hex_75.Thm_SoberonConvexBody_Walsh4_charZ_empty
import Theorems.hex_2a.hex_38.Thm_SoberonConvexBody_Walsh4_char_empty
import Theorems.hex_bd.hex_12.Thm_SoberonConvexBody_Walsh4_transform_empty
attribute [local simp] SoberonConvexBody.SphereGeometry.coordinateReflection_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.signChange_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.sphere_coordinateReflection_apply
attribute [local simp] SoberonConvexBody.Tensors.A_zero
attribute [local simp] SoberonConvexBody.Tensors.IsONFrame.toONBasis_apply
attribute [local simp] SoberonConvexBody.Tensors.coordinateVector_apply
attribute [local simp] SoberonConvexBody.Tensors.inner_coordinateVector_left
attribute [local simp] SoberonConvexBody.Tensors.inner_coordinateVector_right
attribute [local simp] SoberonConvexBody.Tensors.norm_coordinateVector
attribute [local simp] SoberonConvexBody.Walsh4.abs_char
attribute [local simp] SoberonConvexBody.Walsh4.charZ_empty
attribute [local simp] SoberonConvexBody.Walsh4.char_empty
attribute [local simp] SoberonConvexBody.Walsh4.transform_empty


attribute [local simp] SoberonConvexBody.radialMeasure_zero
section
noncomputable section
namespace SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
private theorem fourthRoot_pos {a : ℝ} (ha : 0 < a) : 0 < fourthRoot a := by
  exact Real.sqrt_pos.2 (Real.sqrt_pos.2 ha)
private theorem fourthRoot_pow_four {a : ℝ} (ha : 0 ≤ a) :
    fourthRoot a ^ 4 = a := by
  calc
    fourthRoot a ^ 4 = (Real.sqrt (Real.sqrt a) ^ 2) ^ 2 := by
      simp only [fourthRoot]
      ring
    _ = (Real.sqrt a) ^ 2 := by
      rw [Real.sq_sqrt (Real.sqrt_nonneg a)]
    _ = a := Real.sq_sqrt ha
end SoberonConvexBody
end
end

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
namespace SoberonConvexBody
theorem _root_.solution
    (a : ℝ) (ha : 0 ≤ a) :
    Measure.volumeIoiPow 3
        {r : Set.Ioi (0 : ℝ) | (r : ℝ) ^ 4 ≤ a} =
      ENNReal.ofReal (a / 4) := by
  by_cases ha0 : a = 0
  · subst a
    have hempty :
        {r : Set.Ioi (0 : ℝ) | (r : ℝ) ^ 4 ≤ (0 : ℝ)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro r hr
      have hle : (r : ℝ) ^ 4 ≤ 0 := hr
      exact (not_le_of_gt (pow_pos r.property 4)) hle
    simp [hempty]
  · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    let rho : ℝ := fourthRoot a
    have hrho : 0 < rho := fourthRoot_pos ha'
    let r0 : Set.Ioi (0 : ℝ) := ⟨rho, hrho⟩
    have hrho4 : rho ^ 4 = a := fourthRoot_pow_four ha
    have hslice :
        {r : Set.Ioi (0 : ℝ) | (r : ℝ) ^ 4 ≤ a} = Set.Iic r0 := by
      ext r
      change (r : ℝ) ^ 4 ≤ a ↔ r ≤ r0
      rw [← Subtype.coe_le_coe]
      have hr0 : 0 ≤ (r : ℝ) := le_of_lt r.property
      have hrho0 : 0 ≤ rho := le_of_lt hrho
      have hp :=
        pow_le_pow_iff_left₀ hr0 hrho0 (by norm_num : (4 : ℕ) ≠ 0)
      simpa [r0, hrho4] using hp
    rw [hslice]
    have hdisj : Disjoint (Set.Iio r0) ({r0} : Set (Set.Ioi (0 : ℝ))) := by
      refine Set.disjoint_left.2 ?_
      intro x hx hxr
      have hxlt : x < r0 := hx
      have hxeq : x = r0 := Set.mem_singleton_iff.mp hxr
      exact (ne_of_lt hxlt) hxeq
    have hsingle :
        Measure.volumeIoiPow 3 ({r0} : Set (Set.Ioi (0 : ℝ))) = 0 := by
      rw [Measure.volumeIoiPow,
        withDensity_apply _ (measurableSet_singleton r0)]
      have hbase :
          (Measure.comap Subtype.val volume)
              ({r0} : Set (Set.Ioi (0 : ℝ))) = 0 := by
        rw [comap_subtype_coe_apply measurableSet_Ioi]
        simp
      exact setLIntegral_measure_zero _ _ hbase
    calc
      Measure.volumeIoiPow 3 (Set.Iic r0)
          = Measure.volumeIoiPow 3 (Set.Iio r0 ∪ {r0}) := by
              rw [Set.Iio_union_right]
      _ = Measure.volumeIoiPow 3 (Set.Iio r0) +
            Measure.volumeIoiPow 3 ({r0} : Set (Set.Ioi (0 : ℝ))) := by
              exact measure_union hdisj (measurableSet_singleton r0)
      _ = Measure.volumeIoiPow 3 (Set.Iio r0) := by rw [hsingle, add_zero]
      _ = ENNReal.ofReal ((r0 : ℝ) ^ 4 / 4) := by
            have hpow := Measure.volumeIoiPow_apply_Iio 3 r0
            norm_num at hpow
            exact hpow
      _ = ENNReal.ofReal (a / 4) := by
            simp only [r0]
            rw [hrho4]
end SoberonConvexBody
