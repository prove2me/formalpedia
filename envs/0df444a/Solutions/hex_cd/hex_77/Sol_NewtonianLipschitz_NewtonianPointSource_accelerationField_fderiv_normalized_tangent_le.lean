-- Prove2me | solution 1 for NewtonianLipschitz.NewtonianPointSource.accelerationField_fderiv_normalized_tangent_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T04:05:48.8407+00:00
-- url     : https://prove2.me/submissions/70b889f2-98e8-44a0-ab58-b7d685c22c54

module
public import Definitions.hex_c8.hex_f6.Def_NewtonianLipschitz_SafePlaneReduction
public import Definitions.hex_9f.hex_8d.Def_NewtonianLipschitz_PhysicalTangentialNormalized
public import Theorems.hex_0c.hex_e4.Thm_NewtonianLipschitz_newtonianJacobianMatrix_normalized_tangent_columns_le
public import Theorems.hex_87.hex_f1.Thm_NewtonianLipschitz_matrix3_mulVec_tangent_zero_norm_le
public import Theorems.hex_69.hex_cf.Thm_NewtonianLipschitz_NewtonianPointSource_accelerationField_fderiv_eq_jacobianMatrix
public import Theorems.hex_51.hex_a0.Thm_NewtonianLipschitz_NewtonianPointSource_finiteDifferentialAcceleration_cons
public import Theorems.hex_9e.hex_3c.Thm_NewtonianLipschitz_NewtonianPointSource_finiteDifferentialAcceleration_nil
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
attribute [local simp] NewtonianLipschitz.NewtonianPointSource.finiteDifferentialAcceleration_cons
attribute [local simp] NewtonianLipschitz.NewtonianPointSource.finiteDifferentialAcceleration_nil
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
open Matrix
open NewtonianLipschitz
namespace NewtonianLipschitz
namespace NewtonianPointSource
theorem _root_.solution
    (c : NewtonianPointSource) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : Vec3) (hzero : h 0 = 0) :
    ‖(fderiv ℝ c.accelerationField
      (normalizedVector u v)) h‖ ≤
      (c.gravitationalParameter * (5 / 4 : ℝ)) * ‖h‖ := by
  have hx : normalizedVector u v ≠ 0 := by
    intro hzero_vec
    have hz := congrArg (fun z : Vec3 => z 0) hzero_vec
    simp only [normalizedVector_zero, Pi.zero_apply] at hz
    norm_num at hz
  rw [c.accelerationField_fderiv_eq_jacobianMatrix
    (normalizedVector u v) h hx]
  exact matrix3_mulVec_tangent_zero_norm_le
    (newtonianJacobianMatrix c.gravitationalParameter
      (normalizedVector u v)) h hzero
      (c.gravitationalParameter * (5 / 4 : ℝ))
      (mul_nonneg c.gravitationalParameter_nonneg (by norm_num))
      (fun k => newtonianJacobianMatrix_normalized_tangent_columns_le
        c.gravitationalParameter u v
        c.gravitationalParameter_nonneg hu hv k)
end NewtonianPointSource
end NewtonianLipschitz
