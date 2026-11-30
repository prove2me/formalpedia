-- Prove2me | solution 1 for QEC.Coding.ExpanderCodes.QuaternionGenerators.det_base_matrix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T11:35:26.390766+00:00
-- url     : https://prove2.me/submissions/9f3b31ed-0b04-40d7-953c-f135039d44ed

import Definitions.hex_09.hex_4b.Def_QEC_Coding_ExpanderCodes_QuaternionGenerators
import Definitions.hex_8b.hex_bb.Def_QEC_Coding_ExpanderCodes_ProjectiveDeterminant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.Algebra.Group.Units.Equiv
import Definitions.hex_fa.hex_fa.Def_QEC_Coding_ExpanderCodes_QuaternionMatrix
import Theorems.hex_49.hex_32.Thm_QEC_Coding_ExpanderCodes_QuaternionGenerators_det_matrixCoordinates
import Theorems.hex_85.hex_13.Thm_QEC_Coding_ExpanderCodes_QuaternionGenerators_projectiveMatrixEquiv_mk
import Theorems.hex_4c.hex_7a.Thm_QEC_Coding_ExpanderCodes_ProjectiveDeterminant_toPGL_liftToPSL
import Theorems.hex_05.hex_27.Thm_QEC_Coding_ExpanderCodes_QuaternionGenerators_val_alphaUnit
import Theorems.hex_ca.hex_02.Thm_QEC_Coding_ExpanderCodes_QuaternionGenerators_val_baseUnit
import Theorems.hex_66.hex_d4.Thm_QEC_Coding_ExpanderCodes_QuaternionGenerators_val_primeUnit
attribute [local simp] QEC.Coding.ExpanderCodes.ProjectiveDeterminant.toPGL_liftToPSL
attribute [local simp] QEC.Coding.ExpanderCodes.QuaternionGenerators.val_alphaUnit
attribute [local simp] QEC.Coding.ExpanderCodes.QuaternionGenerators.val_baseUnit
attribute [local simp] QEC.Coding.ExpanderCodes.QuaternionGenerators.val_primeUnit


attribute [local simp] QEC.Coding.ExpanderCodes.QuaternionGenerators.projectiveMatrixEquiv_mk

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.ExpanderCodes QEC.Coding.ExpanderCodes.QuaternionGenerators
universe u
variable {K : Type u} [Field K]
open Matrix
namespace QEC.Coding.ExpanderCodes.QuaternionGenerators
theorem _root_.solution (r y : K) (hOne : 1 + y ≠ 0) :
    Matrix.det (matrixCoordinates r y (base (r ^ 2) y)) = y / (1 + y) := by
  rw [det_matrixCoordinates]
  simp [base]
  field_simp
  ring
end QEC.Coding.ExpanderCodes.QuaternionGenerators
