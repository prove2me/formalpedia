-- Prove2me | Theorems.hex_3d.hex_65.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_finrank_gradedPiece_eq_674d01b78306
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_finrank_gradedPiece_eq_674d01b78306
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:42:28.441042+00:00
-- url     : https://prove2.me/theorems/3d65f54e-f377-4519-bb27-9a50cb2f6f82
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel finrank graded Piece eq 674d01b78306: P2 M Ground Theory Heights  Heights Hilbert Samuel finrank graded Piece eq 674d01b78306
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel finrank graded Piece eq 674d01b78306 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel finrank graded Piece eq 674d01b78306 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IntNumOffBlocks.lean#L53-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IntNumOffBlocks.lean#L53-L72

import Mathlib
import Definitions.hex_65.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Objects
import Definitions.hex_a9.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IntNumOffBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial Filter GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
variable {K : Type*} [DecidableEq K] {ι : K → Type*}
variable [Fintype K] [∀ k, Fintype (ι k)]
omit [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_finrank_gradedPiece_eq_674d01b78306 {P₁ P₂ : Ideal (MvPolynomial (Σ k, ι k) ℂ)} (m : K → ℕ)
    (h : ∀ f ∈ weightedHomogeneousSubmodule ℂ (blockWeight ι) m, f ∈ P₁ ↔ f ∈ P₂) :
    Module.finrank ℂ (gradedPiece P₁ m) = Module.finrank ℂ (gradedPiece P₂ m) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«finrank_gradedPiece_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_finrank_gradedPiece_eq_674d01b78306
