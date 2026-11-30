-- Prove2me | Theorems.hex_3f.hex_c0.Thm_GlobalTheory_T_isBoundedAtImInfty_of_periodic_polynomial_bound
-- name    : GlobalTheory.T.isBoundedAtImInfty_of_periodic_polynomial_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:09:01.578561+00:00
-- url     : https://prove2.me/theorems/3fc0421f-c4be-56fd-9860-dbaaea0f142f
-- title:
--   T: is Bounded At Im Infty of periodic polynomial bound
-- statement:
--   The T construction uses the is Bounded At Im Infty of periodic polynomial bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsBoundedAtImInftyOfPeriodicPolynomialBoundStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsBoundedAtImInftyOfPeriodicPolynomialBoundStatement.lean#L9-L10

import Mathlib
import Definitions.hex_5c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsBoundedAtImInftyOfPeriodicPolynomialBound
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_f0.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsBoundedAtImInftyOfPeriodicPolynomialBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isBoundedAtImInfty_of_periodic_polynomial_bound : ∀ (f : ℍ → ℂ) (h : ℕ) (C : ℝ) (A : ℕ), 0 < h → MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f → (∀ τ : ℍ, f ((h : ℝ) +ᵥ τ) = f τ) → (∀ τ : ℍ, 1 ≤ τ.im → |τ.re| ≤ h → ‖f τ‖ ≤ C * τ.im ^ A) → IsBoundedAtImInfty f := by sorry
