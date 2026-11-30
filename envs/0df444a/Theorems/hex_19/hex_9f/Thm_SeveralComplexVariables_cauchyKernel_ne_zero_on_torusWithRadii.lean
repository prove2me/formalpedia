-- Prove2me | Theorems.hex_19.hex_9f.Thm_SeveralComplexVariables_cauchyKernel_ne_zero_on_torusWithRadii
-- name    : SeveralComplexVariables.cauchyKernel_ne_zero_on_torusWithRadii
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:30:26.926592+00:00
-- url     : https://prove2.me/theorems/199fa9c8-2ddb-4496-9dfa-2a38f6298008
-- title:
--   Several Complex Variables: cauchy Kernel ne zero on torus With Radii
-- statement:
--   A Cauchy kernel has no pole on a coordinate circle when evaluated inside the polydisc.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L114-L120
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L114-L120

module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Definitions.hex_a0.hex_e4.Def_SeveralComplexVariables_Polydisc
set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem SeveralComplexVariables.cauchyKernel_ne_zero_on_torusWithRadii {n : ℕ} {c w : Fin n → ℂ}
    {r : Fin n → ℝ} {θ : Fin n → ℝ} {i : Fin n}
    (hr : ∀ i, 0 < r i) (hw : ‖w i - c i‖ < r i) : torusMap c r θ i ≠ w i := by sorry
