-- Prove2me | Theorems.hex_32.hex_28.Thm_GlobalTheory_T_gauss_valuationSubring_unique_away_finset
-- name    : GlobalTheory.T.gauss_valuationSubring_unique_away_finset
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:26:06.074551+00:00
-- url     : https://prove2.me/theorems/32281531-b25d-4cb6-acae-845739196b1f
-- title:
--   T: gauss valuation Subring unique away finset
-- statement:
--   The T construction uses the gauss valuation Subring unique away finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaussExtensionUniqueOfGaussStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaussExtensionUniqueOfGaussStatement.lean#L8-L9

import Mathlib
import Definitions.hex_69.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussExtensionUniqueOfGauss
import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_52.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussExtensionUniqueOfGaussStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gauss_valuationSubring_unique_away_finset : ∀ {F : Type} [Field F] [CharZero F] [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F] {L : Type} [Field L] [Algebra F L] (t : L), Transcendental F t → FiniteDimensional (IntermediateField.adjoin F {t}) L → ∃ S : Finset ℕ, ∀ q : ℕ, q.Prime → q ∉ S → ∀ V : ValuationSubring F, ((q : ℕ) : F) ∈ V.nonunits → ∀ W₁ W₂ : ValuationSubring L, Gauss t V W₁ → Gauss t V W₂ → W₁ = W₂ := by sorry
