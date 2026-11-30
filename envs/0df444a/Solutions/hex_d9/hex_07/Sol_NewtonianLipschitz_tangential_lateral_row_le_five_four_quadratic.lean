-- Prove2me | solution 1 for NewtonianLipschitz.tangential_lateral_row_le_five_four_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T03:58:06.030962+00:00
-- url     : https://prove2.me/submissions/9a4f7067-2c5d-4495-8495-69bbd30427a6

module
public import Definitions.hex_cc.hex_7b.Def_NewtonianLipschitz_CrossFaceTwoHop
public import Definitions.hex_89.hex_a4.Def_NewtonianLipschitz_TangentialAlgebra
public import Theorems.hex_ba.hex_a4.Thm_NewtonianLipschitz_coordinateAbs_apply
public import Theorems.hex_b1.hex_c7.Thm_NewtonianLipschitz_cycleIndex_one
public import Theorems.hex_a4.hex_a9.Thm_NewtonianLipschitz_cycleIndex_two
public import Theorems.hex_43.hex_d0.Thm_NewtonianLipschitz_cycleIndex_zero
public import Theorems.hex_a7.hex_26.Thm_NewtonianLipschitz_cycleVec_one
public import Theorems.hex_a7.hex_46.Thm_NewtonianLipschitz_cycleVec_two
public import Theorems.hex_8c.hex_57.Thm_NewtonianLipschitz_cycleVec_zero
public import Theorems.hex_db.hex_93.Thm_NewtonianLipschitz_normalizedVector_one
public import Theorems.hex_d1.hex_0f.Thm_NewtonianLipschitz_normalizedVector_two
public import Theorems.hex_cc.hex_48.Thm_NewtonianLipschitz_normalizedVector_zero
public import Theorems.hex_2a.hex_04.Thm_NewtonianLipschitz_ofLp_toPhysicalVec3
public import Theorems.hex_4f.hex_82.Thm_NewtonianLipschitz_swapYZIndex_one
public import Theorems.hex_71.hex_77.Thm_NewtonianLipschitz_swapYZIndex_two
public import Theorems.hex_16.hex_79.Thm_NewtonianLipschitz_swapYZIndex_zero
public import Theorems.hex_0d.hex_cf.Thm_NewtonianLipschitz_swapYZVec_one
public import Theorems.hex_ef.hex_7b.Thm_NewtonianLipschitz_swapYZVec_two
public import Theorems.hex_64.hex_d5.Thm_NewtonianLipschitz_swapYZVec_zero
public import Theorems.hex_a2.hex_de.Thm_NewtonianLipschitz_toPhysicalVec3_apply
public import Theorems.hex_66.hex_95.Thm_NewtonianLipschitz_toPhysicalVec3_zero
attribute [local simp] NewtonianLipschitz.coordinateAbs_apply
attribute [local simp] NewtonianLipschitz.cycleIndex_one
attribute [local simp] NewtonianLipschitz.cycleIndex_two
attribute [local simp] NewtonianLipschitz.cycleIndex_zero
attribute [local simp] NewtonianLipschitz.cycleVec_one
attribute [local simp] NewtonianLipschitz.cycleVec_two
attribute [local simp] NewtonianLipschitz.cycleVec_zero
attribute [local simp] NewtonianLipschitz.normalizedVector_one
attribute [local simp] NewtonianLipschitz.normalizedVector_two
attribute [local simp] NewtonianLipschitz.normalizedVector_zero
attribute [local simp] NewtonianLipschitz.ofLp_toPhysicalVec3
attribute [local simp] NewtonianLipschitz.swapYZIndex_one
attribute [local simp] NewtonianLipschitz.swapYZIndex_two
attribute [local simp] NewtonianLipschitz.swapYZIndex_zero
attribute [local simp] NewtonianLipschitz.swapYZVec_one
attribute [local simp] NewtonianLipschitz.swapYZVec_two
attribute [local simp] NewtonianLipschitz.swapYZVec_zero
attribute [local simp] NewtonianLipschitz.toPhysicalVec3_apply
attribute [local simp] NewtonianLipschitz.toPhysicalVec3_zero



set_option autoImplicit true
@[expose] public section
public section
open NewtonianLipschitz
namespace NewtonianLipschitz
theorem _root_.solution
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |2 * u ^ 2 - 1 - v ^ 2| + 3 * u * v ≤
      (5 / 4 : ℝ) * (1 + u ^ 2 + v ^ 2) ^ 2 := by
  let t : ℝ := u ^ 2 + v ^ 2
  have h_abs :
      |2 * u ^ 2 - 1 - v ^ 2| ≤
        1 + 2 * u ^ 2 + v ^ 2 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg u, sq_nonneg v]
  have h_product : 3 * u * v ≤ (3 / 2 : ℝ) * t := by
    dsimp [t]
    nlinarith [sq_nonneg (u - v)]
  have h_base :
      1 + 2 * u ^ 2 + v ^ 2 ≤ 1 + 2 * t := by
    dsimp [t]
    nlinarith [sq_nonneg v]
  have h_quadratic :
      1 + (7 / 2 : ℝ) * t ≤ (5 / 4 : ℝ) * (1 + t) ^ 2 := by
    nlinarith [sq_nonneg (5 * t - 2)]
  calc
    |2 * u ^ 2 - 1 - v ^ 2| + 3 * u * v
        ≤ (1 + 2 * u ^ 2 + v ^ 2) + 3 * u * v :=
          add_le_add h_abs le_rfl
    _ ≤ (1 + 2 * t) + (3 / 2 : ℝ) * t :=
          add_le_add h_base h_product
    _ = 1 + (7 / 2 : ℝ) * t := by ring
    _ ≤ (5 / 4 : ℝ) * (1 + t) ^ 2 := h_quadratic
    _ = (5 / 4 : ℝ) * (1 + u ^ 2 + v ^ 2) ^ 2 := by
      rw [show t = u ^ 2 + v ^ 2 from rfl]
      ring
end NewtonianLipschitz
