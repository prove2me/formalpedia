-- Prove2me | Theorems.hex_07.hex_8b.Thm_SeveralComplexVariables_multiIndexMonomial_apply
-- name    : SeveralComplexVariables.multiIndexMonomial_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:05:21.52825+00:00
-- url     : https://prove2.me/theorems/078b4a8d-2d90-4c29-983d-91e1c4d5160a
-- title:
--   Several Complex Variables: multi Index Monomial apply
-- statement:
--   On the diagonal, `multiIndexMonomial` evaluates to the usual multi-index monomial.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchySeries.lean#L48-L51
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchySeries.lean#L48-L51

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

theorem SeveralComplexVariables.multiIndexMonomial_apply {d n : ℕ} (m : Fin d → ℕ)
    (hm : ∑ i, m i = n) (w : Fin d → ℂ) :
    multiIndexMonomial m hm (fun _ => w) = ∏ i, w i ^ m i := by sorry
