-- Prove2me | Theorems.hex_23.hex_7f.Thm_GlobalTheory_BadShare_series_weight_lower_bound
-- name    : GlobalTheory.BadShare.series_weight_lower_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:14:36.856306+00:00
-- url     : https://prove2.me/theorems/237f91fa-dc8c-5709-8bc5-7d88ed87d01f
-- title:
--   Bad Share: series weight lower bound
-- statement:
--   The Bad Share construction uses the series weight lower bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SeriesRepresentationWeightLowerBound.lean#L15-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SeriesRepresentationWeightLowerBound.lean#L15-L55

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_81.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubgroupCharacterIdempotentPropertiesStatement
import Definitions.hex_86.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardGeneralLinearGroupPrimeFieldStatement
import Definitions.hex_f3.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankLevelIdempotentLowerBoundGenericStatement
import Definitions.hex_ab.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardLevelDatumGroupMulPowStatement
import Definitions.hex_76.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumSubgroupCharacterPropertiesStatement
import Definitions.hex_87.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SquarefreeLabelTorusCardBoundsAndMulStatement
import Definitions.hex_8f.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CentralIdempotentIrreducibleCharacterPropsStatement
import Definitions.hex_80.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SeriesRepresentationWeightLowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare

theorem GlobalTheory.BadShare.series_weight_lower_bound : ∀ (g : ℕ) [Fact g.Prime] (N : ℕ), ∀ (L : Lev g N) (τ : (ZMod g)[X] → GG g N → ℂ), IsSeries τ → ∀ f ∈ sqSet g N, ∃ w : ℝ, conv (zc (τ f)) L.e 1 = (w : ℂ) * L.e 1 ∧ (1 - 1 / (g : ℝ)) * ((torusCard g f : ℝ))⁻¹ ≤ w := by sorry
