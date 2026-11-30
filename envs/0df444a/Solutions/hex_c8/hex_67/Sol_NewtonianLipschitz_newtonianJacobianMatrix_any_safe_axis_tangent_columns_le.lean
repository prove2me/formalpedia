-- Prove2me | solution 1 for NewtonianLipschitz.newtonianJacobianMatrix_any_safe_axis_tangent_columns_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T04:09:32.652175+00:00
-- url     : https://prove2.me/submissions/2d06ea17-26a8-4a2c-86a0-7143e7884335

module
public import Definitions.hex_29.hex_45.Def_NewtonianLipschitz_PhysicalTangentialFirstAxis
public import Definitions.hex_06.hex_29.Def_NewtonianLipschitz_PhysicalTangentialAllAxes
public import Theorems.hex_63.hex_07.Thm_NewtonianLipschitz_newtonianJacobianMatrix_second_safe_axis_tangent_columns_le
public import Theorems.hex_73.hex_01.Thm_NewtonianLipschitz_newtonianJacobianMatrix_third_safe_axis_tangent_columns_le
public import Theorems.hex_51.hex_a0.Thm_NewtonianLipschitz_NewtonianPointSource_finiteDifferentialAcceleration_cons
public import Theorems.hex_9e.hex_3c.Thm_NewtonianLipschitz_NewtonianPointSource_finiteDifferentialAcceleration_nil
public import Theorems.hex_ba.hex_a4.Thm_NewtonianLipschitz_coordinateAbs_apply
public import Theorems.hex_b1.hex_c7.Thm_NewtonianLipschitz_cycleIndex_one
public import Theorems.hex_a4.hex_a9.Thm_NewtonianLipschitz_cycleIndex_two
public import Theorems.hex_43.hex_d0.Thm_NewtonianLipschitz_cycleIndex_zero
public import Theorems.hex_a7.hex_26.Thm_NewtonianLipschitz_cycleVec_one
public import Theorems.hex_a7.hex_46.Thm_NewtonianLipschitz_cycleVec_two
public import Theorems.hex_8c.hex_57.Thm_NewtonianLipschitz_cycleVec_zero
public import Theorems.hex_e7.hex_ac.Thm_NewtonianLipschitz_newtonianJacobianMatrix_first_safe_axis_tangent_columns_le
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
theorem _root_.solution
    (μ d : ℝ) (x : Vec3) (k i : Fin 3)
    (hμ : 0 ≤ μ) (hd : 0 < d) (hx : d ≤ |x i|) :
    (if i = 0 then
      |newtonianJacobianMatrix μ x k 1| +
        |newtonianJacobianMatrix μ x k 2|
     else if i = 1 then
      |newtonianJacobianMatrix μ x k 0| +
        |newtonianJacobianMatrix μ x k 2|
     else
      |newtonianJacobianMatrix μ x k 0| +
        |newtonianJacobianMatrix μ x k 1|) ≤
        (1 / d ^ 3) * (μ * (5 / 4 : ℝ)) := by
  fin_cases i
  · simpa using
      newtonianJacobianMatrix_first_safe_axis_tangent_columns_le
        μ d x k hμ hd hx
  · simpa using
      newtonianJacobianMatrix_second_safe_axis_tangent_columns_le
        μ d x k hμ hd hx
  · simpa using
      newtonianJacobianMatrix_third_safe_axis_tangent_columns_le
        μ d x k hμ hd hx
end NewtonianLipschitz
