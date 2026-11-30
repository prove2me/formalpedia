-- Prove2me | Theorems.hex_1c.hex_aa.Thm_SeveralComplexVariables_partialDeriv_finset_sum
-- name    : SeveralComplexVariables.partialDeriv_finset_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:06:49.157183+00:00
-- url     : https://prove2.me/theorems/1caa257e-0fae-5778-9f55-ce29d9cec0f2
-- title:
--   Several Complex Variables: partial Deriv finset sum
-- statement:
--   Coordinate differentiation commutes with a finite sum of differentiable functions.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Derivatives.lean#L82-L85
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Derivatives.lean#L82-L85

module
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function Set
open scoped Classical Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem SeveralComplexVariables.partialDeriv_finset_sum {α : Type*} {f : α → (ι → ℂ) → F}
    (t : Finset α) {z : ι → ℂ} (hf : ∀ a ∈ t, DifferentiableAt ℂ (f a) z) (i : ι) :
    partialDeriv i (fun w => ∑ a ∈ t, f a w) z = ∑ a ∈ t, partialDeriv i (f a) z := by sorry
