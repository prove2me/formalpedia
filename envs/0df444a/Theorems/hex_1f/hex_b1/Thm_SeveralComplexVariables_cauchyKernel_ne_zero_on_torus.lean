-- Prove2me | Theorems.hex_1f.hex_b1.Thm_SeveralComplexVariables_cauchyKernel_ne_zero_on_torus
-- name    : SeveralComplexVariables.cauchyKernel_ne_zero_on_torus
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:12:20.670042+00:00
-- url     : https://prove2.me/theorems/1fb12e75-780b-5f70-bcf0-72ddee5fb7b5
-- title:
--   Several Complex Variables: cauchy Kernel ne zero on torus
-- statement:
--   A point strictly inside a coordinate disc does not meet the corresponding coordinate circle,
--   so its Cauchy kernel has no pole on the torus.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L183-L189
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L183-L189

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

theorem SeveralComplexVariables.cauchyKernel_ne_zero_on_torus {n : ℕ} {c w : Fin n → ℂ} {R : ℝ} {θ : Fin n → ℝ}
    {i : Fin n} (hR : 0 < R) (hw : ‖w i - c i‖ < R) :
    torusMap c (fun _ => R) θ i ≠ w i := by sorry
