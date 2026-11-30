-- Prove2me | Theorems.hex_07.hex_e2.Thm_SeveralComplexVariables_norm_multiIndexMonomial_le
-- name    : SeveralComplexVariables.norm_multiIndexMonomial_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:05:10.084268+00:00
-- url     : https://prove2.me/theorems/07e20d29-0898-582d-a1d1-53df9ca5abe8
-- title:
--   Several Complex Variables: norm multi Index Monomial le
-- statement:
--   The operator norm of `multiIndexMonomial` is at most one for the sup norm.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchySeries.lean#L54-L62
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchySeries.lean#L54-L62

module
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Definitions.hex_d1.hex_ea.Def_SeveralComplexVariables_CauchyIntegral
public import Definitions.hex_1e.hex_42.Def_SeveralComplexVariables_CauchySeries
set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem SeveralComplexVariables.norm_multiIndexMonomial_le {d n : ℕ} (m : Fin d → ℕ)
    (hm : ∑ i, m i = n) : ‖multiIndexMonomial m hm‖ ≤ 1 := by sorry
