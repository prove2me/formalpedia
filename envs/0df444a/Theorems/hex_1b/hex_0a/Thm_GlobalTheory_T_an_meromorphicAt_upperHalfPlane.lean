-- Prove2me | Theorems.hex_1b.hex_0a.Thm_GlobalTheory_T_an_meromorphicAt_upperHalfPlane
-- name    : GlobalTheory.T.an_meromorphicAt_upperHalfPlane
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:03:45.958957+00:00
-- url     : https://prove2.me/theorems/1b0a7b5f-f567-45e8-a551-fb24fcc47d7a
-- title:
--   T: an meromorphic At upper Half Plane
-- statement:
--   The T construction uses the an meromorphic At upper Half Plane property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AnMeromorphicAtUpperHalfPlaneStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AnMeromorphicAtUpperHalfPlaneStatement.lean#L8-L9

import Mathlib
import Definitions.hex_97.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AnMeromorphicAtUpperHalfPlane
import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_57.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AnMeromorphicAtUpperHalfPlaneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.KZ
open Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.an_meromorphicAt_upperHalfPlane : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} (X : Tower Ω ε) (x : X.K) (φ : ℂ → ℂ), X.an x = (φ : Mero) → ∀ τ : ℂ, τ ∈ Hs → MeromorphicAt φ τ ∧ (x ≠ 0 → meromorphicOrderAt φ τ ≠ ⊤) := by sorry
