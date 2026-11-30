-- Prove2me | Theorems.hex_42.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_Targets_NumberFieldBoxCount_card_eq_e3680e6d1a56
-- name    : P2M_GroundTheory_Heights__Heights_Targets_NumberFieldBoxCount_card_eq_e3680e6d1a56
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:17:18.86384+00:00
-- url     : https://prove2.me/theorems/42a99a47-0cdd-5425-aea6-0182b539bdf3
-- title:
--   P2 M Ground Theory Heights  Heights Targets Number Field Box Count card eq e3680e6d1a56: P2 M Ground Theory Heights  Heights Targets Number Field Box Count card eq e3680e6d1a56
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Number Field Box Count card eq e3680e6d1a56 construction uses the P2 M Ground Theory Heights  Heights Targets Number Field Box Count card eq e3680e6d1a56 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PNumberFieldBoxCount.lean#L47-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PNumberFieldBoxCount.lean#L47-L59

import Mathlib
import Definitions.hex_8c.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNumberFieldBoxCount
import Definitions.hex_49.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLatticeImageZLattice
import Definitions.hex_f5.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCovolumeRelIndex
import Definitions.hex_5f.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsEmbeddingSumPlaces
import Definitions.hex_c2.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsMixedBoxCount
import Definitions.hex_1a.hex_f6.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PNumberFieldBoxCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory
open GroundTheory.Heights₂.Heights.Targets.NumberFieldBoxCount

theorem P2M_GroundTheory_Heights__Heights_Targets_NumberFieldBoxCount_card_eq_e3680e6d1a56 {F : Type*} [Field F] [NumberField F] (ρ : (F →+* ℂ) → ℝ)
    (hρc : ∀ σ, ρ (ComplexEmbedding.conjugate σ) = ρ σ) (L : AddSubgroup F) :
    Nat.card {x : L // ∀ σ : F →+* ℂ, ‖σ (x : F)‖ ≤ ρ σ} =
      {y : mixedSpace F | y ∈ latticeImage F L ∧ ∀ w, normAtPlace w y ≤ ρ w.embedding}.ncard := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«NumberFieldBoxCount».«card_eq» := P2M_GroundTheory_Heights__Heights_Targets_NumberFieldBoxCount_card_eq_e3680e6d1a56
