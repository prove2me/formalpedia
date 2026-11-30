-- Prove2me | Theorems.hex_19.hex_a3.Thm_GlobalTheory_haar_UJ_isMulRightInvariant
-- name    : GlobalTheory.haar_UJ_isMulRightInvariant
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:27:37.704582+00:00
-- url     : https://prove2.me/theorems/19a359e5-fe6f-4fba-8afe-499daee991e6
-- title:
--   Global Theory: haar UJ is Mul Right Invariant
-- statement:
--   The Global Theory construction uses the haar UJ is Mul Right Invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndefiniteUnitaryGroupHaarIsMulRightInvariant.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndefiniteUnitaryGroupHaarIsMulRightInvariant.lean#L10-L14

import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_c2.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteUnitaryGroupHaarIsMulRightInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open Formalism.REAL (UJ KG toM toMK muK expG inG Jm Kset)
open GlobalTheory

theorem GlobalTheory.haar_UJ_isMulRightInvariant : ∀ (n : ℕ) (ε : Fin n → Bool) (μ : Measure (UJ ε)) [μ.IsHaarMeasure], μ.IsMulRightInvariant := by sorry
