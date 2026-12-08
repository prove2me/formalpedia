-- Prove2me | Theorems.hex_44.hex_9b.Thm_GlobalTheory_CuspRapid_lieD_le_of_basis
-- name    : GlobalTheory.CuspRapid.lieD_le_of_basis
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T02:09:04.895752+00:00
-- url     : https://prove2.me/theorems/449b4014-b6be-53a0-a255-84b2e3cd254c
-- title:
--   Cusp Rapid: lie D le of basis
-- statement:
--   The Cusp Rapid construction uses the lie D le of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieDerivativeLeOfBoundOnFiniteDirections.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieDerivativeLeOfBoundOnFiniteDirections.lean#L20-L23

import Mathlib
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_1d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeLeOfBoundOnFiniteDirections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open GlobalTheory GlobalTheory.CuspRapid

theorem GlobalTheory.CuspRapid.lieD_le_of_basis : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), ∃ (B : Finset (Lie E a)) (C : ℝ), 0 ≤ C ∧ ∀ (ψ : GA E a → ℂ) (g : GA E a) (X : Lie E a) (M : ℝ), (∀ Y ∈ B, ‖lieD Y ψ g‖ ≤ M) → 0 ≤ M → ‖lieD X ψ g‖ ≤ C * ‖X‖ * M := by sorry
