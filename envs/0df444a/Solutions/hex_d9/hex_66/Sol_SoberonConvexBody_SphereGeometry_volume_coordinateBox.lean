-- Prove2me | solution 1 for SoberonConvexBody.SphereGeometry.volume_coordinateBox
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:12:51.373221+00:00
-- url     : https://prove2.me/submissions/3c330f3a-cc6d-40e3-b67f-9df48dd8250b

import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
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
    (volume : Measure V) (coordinateBox i h) = ENNReal.ofReal (16 * h) := by
  classical
  let w : Fin 4 -> Real := fun j => if j = i then h else 1
  let S : Set (Fin 4 -> Real) := Set.univ.pi (fun j => Set.Icc (-(w j)) (w j))
  have hS : MeasurableSet S := by
    apply MeasurableSet.univ_pi
    intro j
    exact measurableSet_Icc
  have hpre : (WithLp.ofLp : V -> Fin 4 -> Real) ⁻¹' S = coordinateBox i h := by
    ext x
    simp [S, w, coordinateBox, abs_le, Pi.le_def, forall_and]
  calc
    (volume : Measure V) (coordinateBox i h)
        = (volume : Measure V) (WithLp.ofLp ⁻¹' S) := by rw [hpre]
    _ = (Measure.map (WithLp.ofLp : V -> Fin 4 -> Real) volume) S := by
      rw [Measure.map_apply (WithLp.measurable_ofLp 2 (Fin 4 -> Real)) hS]
    _ = (volume : Measure (Fin 4 -> Real)) S := by
      rw [(PiLp.volume_preserving_ofLp (Fin 4)).map_eq]
    _ = ∏ j : Fin 4, ENNReal.ofReal (2 * w j) := by
      rw [volume_pi_pi]
      apply Finset.prod_congr rfl
      intro j _
      rw [Real.volume_Icc]
      congr 1
      ring
    _ = ENNReal.ofReal (16 * h) := by
      have h16 : ENNReal.ofReal (16 * h) =
          ENNReal.ofReal 2 * ENNReal.ofReal 2 * ENNReal.ofReal 2 * ENNReal.ofReal (2 * h) := by
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2 * 2),
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2 * 2 * 2)]
        congr 1; ring
      rw [Fin.prod_univ_four, h16]
      fin_cases i <;>
        (dsimp only [w]
         simp only [show (0 : Fin 4) = ⟨0, by decide⟩ from rfl,
           show (1 : Fin 4) = ⟨1, by decide⟩ from rfl,
           show (2 : Fin 4) = ⟨2, by decide⟩ from rfl,
           show (3 : Fin 4) = ⟨3, by decide⟩ from rfl,
           Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, mul_one]
         try ring)
end SoberonConvexBody.SphereGeometry
