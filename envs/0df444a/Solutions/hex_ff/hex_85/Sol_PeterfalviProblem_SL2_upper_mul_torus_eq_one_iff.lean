-- Prove2me | solution 1 for PeterfalviProblem.SL2.upper_mul_torus_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:50:48.04518+00:00
-- url     : https://prove2.me/submissions/b9411078-f2a2-49d3-9ffa-d19d20432b79

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
attribute [local simp] PeterfalviProblem.normOneMulAction_apply



set_option autoImplicit false
open PeterfalviProblem
open Matrix
open scoped Pointwise
open PeterfalviProblem.SL2
variable {F : Type*} [Field F]
namespace PeterfalviProblem.SL2
theorem _root_.solution (a : F) (u : Fˣ) :
    upper a * torus u = 1 ↔ a = 0 ∧ u = 1 := by
  constructor
  · intro h
    have h' : (upper a * torus u : Matrix (Fin 2) (Fin 2) F) = 1 := by
      rw [← SpecialLinearGroup.coe_mul, h, SpecialLinearGroup.coe_one]
    rw [coe_upper, coe_torus, Matrix.mul_fin_two, Matrix.one_fin_two] at h'
    have h00 := congrFun (congrFun h' 0) 0
    have h01 := congrFun (congrFun h' 0) 1
    simp only [one_mul, mul_zero, add_zero, Units.val_inv_eq_inv_val, zero_add, zero_mul,
      Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one, Units.val_eq_one,
      cons_val_one, mul_eq_zero, inv_eq_zero, Units.ne_zero, or_false] at h00 h01
    exact ⟨h01, h00⟩
  · rintro ⟨rfl, rfl⟩
    rw [upper_zero, torus_one, one_mul]
end PeterfalviProblem.SL2
