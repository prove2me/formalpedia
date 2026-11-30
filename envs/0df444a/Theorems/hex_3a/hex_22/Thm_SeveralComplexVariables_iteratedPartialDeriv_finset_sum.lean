-- Prove2me | Theorems.hex_3a.hex_22.Thm_SeveralComplexVariables_iteratedPartialDeriv_finset_sum
-- name    : SeveralComplexVariables.iteratedPartialDeriv_finset_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:06:54.347052+00:00
-- url     : https://prove2.me/theorems/3a22d0b7-2edf-5a02-ba22-0fa189440859
-- title:
--   Several Complex Variables: iterated Partial Deriv finset sum
-- statement:
--   Mixed coordinate differentiation commutes with finite sums of holomorphic functions.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Derivatives.lean#L169-L184
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Derivatives.lean#L169-L184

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
variable [CompleteSpace F]

theorem SeveralComplexVariables.iteratedPartialDeriv_finset_sum {α : Type*} {U : Set (ι → ℂ)}
    {f : α → (ι → ℂ) → F} (t : Finset α) (hf : ∀ a ∈ t, AnalyticOnNhd ℂ (f a) U)
    (hU : IsOpen U) (is : List ι) :
    EqOn (iteratedPartialDeriv is (fun z => ∑ a ∈ t, f a z))
      (fun z => ∑ a ∈ t, iteratedPartialDeriv is (f a) z) U := by sorry
