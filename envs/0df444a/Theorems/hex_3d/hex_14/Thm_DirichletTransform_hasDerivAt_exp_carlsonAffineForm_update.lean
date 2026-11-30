-- Prove2me | Theorems.hex_3d.hex_14.Thm_DirichletTransform_hasDerivAt_exp_carlsonAffineForm_update
-- name    : DirichletTransform.hasDerivAt_exp_carlsonAffineForm_update
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:15:00.910097+00:00
-- url     : https://prove2.me/theorems/3d14501e-1d30-5004-b989-17bea6404fac
-- title:
--   Dirichlet Transform: has Deriv At exp carlson Affine Form update
-- statement:
--   Varying coordinate `i` of `z`, the derivative of the exponential Carlson kernel is the
--   kernel multiplied by the simplex coordinate `u i`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Basic.lean#L34-L39
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Basic.lean#L34-L39

module
public import Definitions.hex_3a.hex_81.Def_Dirichlet_Average_Associated_Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Definitions.hex_a0.hex_e9.Def_Carlson_S_Basic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.hasDerivAt_exp_carlsonAffineForm_update
    (z : ι → ℂ) (u : ι → ℝ) (i : ι) :
    HasDerivAt (fun w ↦ exp (carlsonAffineForm (Function.update z i w) u))
      ((u i : ℂ) * exp (carlsonAffineForm z u)) (z i) := by sorry
