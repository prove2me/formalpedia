-- Prove2me | solution 1 for PeterfalviProblem.SL2.upper_one_conj_elemY
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:52:54.560251+00:00
-- url     : https://prove2.me/submissions/fd7874da-32cd-479f-b6d9-b11ad4e49178

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example
import Theorems.hex_bf.hex_06.Thm_PeterfalviProblem_SL2_coe_elemY_sq
import Theorems.hex_96.hex_31.Thm_PeterfalviProblem_SL2_upper_one_inv
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
attribute [local simp] PeterfalviProblem.normOneMulAction_apply



set_option autoImplicit false
open PeterfalviProblem
open Matrix
open scoped Pointwise
open PeterfalviProblem.SL2
variable {F : Type*} [Field F]
variable [CharP F 2]
namespace PeterfalviProblem.SL2
theorem _root_.solution :
    upper (1 : F) * elemY * (upper (1 : F))⁻¹ = elemY ^ 2 := by
  apply Subtype.ext
  rw [upper_one_inv, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, coe_elemY_sq,
    coe_upper, coe_elemY, Matrix.mul_fin_two, Matrix.mul_fin_two]
  simp [CharTwo.add_self_eq_zero]
end PeterfalviProblem.SL2
