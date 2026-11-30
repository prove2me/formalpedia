-- Prove2me | Theorems.hex_2c.hex_f5.Thm_DirichletTransform_carlsonDividedDifference_eq_integral
-- name    : DirichletTransform.carlsonDividedDifference_eq_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:42:59.288159+00:00
-- url     : https://prove2.me/theorems/2cf54dd3-917b-50ee-80c1-89d43d7cfb3c
-- title:
--   Dirichlet Transform: carlson Divided Difference eq integral
-- statement:
--   The factorial in the divided difference cancels the probability normalization.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/NewtonTaylor.lean#L120-L125
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/NewtonTaylor.lean#L120-L125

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

theorem DirichletTransform.carlsonDividedDifference_eq_integral (z : Fin (n + 1) → ℂ) (f : ℂ → ℂ) :
    carlsonDividedDifference n f z =
      ∫ v in posSimplexFin n 1, iteratedDeriv n f (carlsonAffineForm z (finSimplexPoint v)) := by sorry
