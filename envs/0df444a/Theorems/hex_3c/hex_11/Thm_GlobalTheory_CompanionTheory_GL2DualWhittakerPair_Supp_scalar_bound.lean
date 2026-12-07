-- Prove2me | Theorems.hex_3c.hex_11.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Supp_scalar_bound
-- name    : GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Supp.scalar_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:49:20.922169+00:00
-- url     : https://prove2.me/theorems/3c11bcb9-1d10-5f86-9a51-de97edd3dd12
-- title:
--   Supp: scalar bound
-- statement:
--   The Supp construction uses the scalar bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightPartialFourierSupportBounded.lean#L44-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightPartialFourierSupportBounded.lean#L44-L69

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_c9.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PartialFourierInversion
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightPartialFourierSupportBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Supp
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Supp.scalar_bound (ψ : AddChar F Circle) (hψ : ψ ≠ 1) {U : Set F} (hU : U ∈ 𝓝 (0 : F)) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ c : F, (∀ t ∈ U, ψ (t * c) = 1) → (modulus c : ℝ) ≤ R₀ := by sorry
