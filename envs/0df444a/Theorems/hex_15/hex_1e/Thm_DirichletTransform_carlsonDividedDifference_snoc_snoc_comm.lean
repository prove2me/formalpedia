-- Prove2me | Theorems.hex_15.hex_1e.Thm_DirichletTransform_carlsonDividedDifference_snoc_snoc_comm
-- name    : DirichletTransform.carlsonDividedDifference_snoc_snoc_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:44:31.794707+00:00
-- url     : https://prove2.me/theorems/151e07d0-26f2-5582-8a83-aef749dae91e
-- title:
--   Dirichlet Transform: carlson Divided Difference snoc snoc comm
-- statement:
--   Exchanging the final two nodes does not change a divided difference.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/NewtonTaylor.lean#L223-L245
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/NewtonTaylor.lean#L223-L245

module
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Definitions.hex_c7.hex_7b.Def_Dirichlet_Average_Real
public import Definitions.hex_6c.hex_e8.Def_StdSimplexMeasure_SimplexFTC
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Definitions.hex_ba.hex_c1.Def_Dirichlet_Average_NewtonTaylor
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonDividedDifference_snoc_snoc_comm (n : ℕ) (f : ℂ → ℂ)
    (z : Fin n → ℂ) (x y : ℂ) :
    carlsonDividedDifference (n + 1) f (Fin.snoc (Fin.snoc z x) y) =
      carlsonDividedDifference (n + 1) f (Fin.snoc (Fin.snoc z y) x) := by sorry
