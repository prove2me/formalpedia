-- Prove2me | solution 2 for SoberonConvexBody.SphereGeometry.sphereVolume_coordinateStrip_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:31:51.723366+00:00
-- url     : https://prove2.me/submissions/3125f916-d3ca-4f00-943f-dc283d50b25a

import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
import Theorems.hex_d9.hex_66.Thm_SoberonConvexBody_SphereGeometry_volume_coordinateBox
import Theorems.hex_20.hex_bd.Thm_SoberonConvexBody_SphereGeometry_measurableSet_coordinateStrip
import Theorems.hex_26.hex_3c.Thm_SoberonConvexBody_SphereGeometry_coordinateReflection_apply
import Theorems.hex_87.hex_93.Thm_SoberonConvexBody_SphereGeometry_sphere_coordinateReflection_apply
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.coordinateReflection_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.sphere_coordinateReflection_apply
attribute [local simp] SoberonConvexBody.Tensors.A_zero
attribute [local simp] SoberonConvexBody.Tensors.IsONFrame.toONBasis_apply



set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace SoberonConvexBody.SphereGeometry
theorem _root_.solution (i : Fin 4) (h : Real) (hh : 0 ≤ h) :
    sphereVolume (coordinateStrip i h) ≤ ENNReal.ofReal (64 * h) := by
  let cone : Set V := Ioo (0 : Real) 1 •
    ((Subtype.val : UnitSphere -> V) '' coordinateStrip i h)
  have hsub : cone ⊆ coordinateBox i h := by
    rintro x ⟨r, hr, y, ⟨u, hu, rfl⟩, rfl⟩
    intro j
    change |r * (u : V) j| ≤ if j = i then h else 1
    rw [abs_mul, abs_of_pos hr.1]
    have hmul : r * |(u : V) j| ≤ |(u : V) j| := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hr.2.le) (abs_nonneg ((u : V) j))]
    by_cases hj : j = i
    · subst j
      simp only [if_true]
      exact hmul.trans hu
    · simp only [if_neg hj]
      have hn : |(u : V) j| ≤ 1 := by
        simpa only [Real.norm_eq_abs, norm_coe] using PiLp.norm_apply_le (u : V) j
      exact hmul.trans hn
  have hdim : Module.finrank Real V = 4 := by simp [V, Tensors.E4]
  calc
    sphereVolume (coordinateStrip i h) = (4 : ENNReal) * (volume : Measure V) cone := by
      rw [sphereVolume, Measure.toSphere_apply' _ (measurableSet_coordinateStrip i h)]
      simp [hdim, cone]
    _ ≤ 4 * (volume : Measure V) (coordinateBox i h) := by
      gcongr
    _ = 4 * ENNReal.ofReal (16 * h) := by rw [volume_coordinateBox i h hh]
    _ = ENNReal.ofReal (64 * h) := by
      rw [show (4 : ENNReal) = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : Real) ≤ 4)]
      congr 1
      ring
end SoberonConvexBody.SphereGeometry
