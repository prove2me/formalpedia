-- Prove2me | Theorems.hex_04.hex_2f.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_mem_of_mem_closure_of_finite
-- name    : UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.mem_of_mem_closure_of_finite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:29:44.443992+00:00
-- url     : https://prove2.me/theorems/042faff5-8c3e-42e3-b3f6-30f70bd2d00e
-- title:
--   Invariant Submodule Monic Polynomial: mem of mem closure of finite
-- statement:
--   The Invariant Submodule Monic Polynomial construction uses the mem of mem closure of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/UnipotentBlockMatrices/ClosureOrbits/FinClosure.lean#L18-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/UnipotentBlockMatrices/ClosureOrbits/FinClosure.lean#L18-L80

import Mathlib
import Definitions.hex_4f.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosureOrbits_FinClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {Γ : Type*}

theorem UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.mem_of_mem_closure_of_finite (ρ : Γ → H →ₗ[ℂ] H) (hρ : ∀ g, ∃ g', ∀ x y, ⟪x, ρ g y⟫_ℂ = ⟪ρ g' x, y⟫_ℂ)
    (W F E₀ : Submodule ℂ H) [FiniteDimensional ℂ E₀] (hF : ∀ g, ∀ x ∈ F, ρ g x ∈ F)
    (hW : ∀ w ∈ W, ∃ S ≤ W, FiniteDimensional ℂ S ∧ w ∈ S ∧ ∀ g, ∀ x ∈ S, ρ g x ∈ S)
    (hE : ∀ S ≤ W, (∀ g, ∀ x ∈ S, ρ g x ∈ S) → S ⊓ Fᗮ = ⊥ → S ≤ E₀)
    {v : H} (hvF : v ∈ F) (hv : v ∈ W.topologicalClosure) : v ∈ W := by sorry
