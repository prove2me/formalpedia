-- Prove2me | solution 1 for PeterfalviProblem.SL2.elemW_conj_torus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:52:51.521812+00:00
-- url     : https://prove2.me/submissions/78ee9d80-56a2-4e7b-a0e1-83e072be9337

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example
import Theorems.hex_5d.hex_06.Thm_PeterfalviProblem_SL2_elemW_inv

set_option autoImplicit false
open PeterfalviProblem
open Matrix
open scoped Pointwise
open PeterfalviProblem.SL2
variable {F : Type*} [Field F]
variable [CharP F 2]
namespace PeterfalviProblem.SL2
theorem _root_.solution (u : Fˣ) :
    elemW * torus u * (elemW (F := F))⁻¹ = torus u⁻¹ := by
  apply Subtype.ext
  rw [elemW_inv, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, coe_elemW, coe_torus,
    coe_torus, Matrix.mul_fin_two, Matrix.mul_fin_two]
  norm_num [Units.val_inv_eq_inv_val]
end PeterfalviProblem.SL2
