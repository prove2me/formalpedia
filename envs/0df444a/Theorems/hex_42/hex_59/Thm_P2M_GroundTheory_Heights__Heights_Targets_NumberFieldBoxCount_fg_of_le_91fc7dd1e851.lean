-- Prove2me | Theorems.hex_42.hex_59.Thm_P2M_GroundTheory_Heights__Heights_Targets_NumberFieldBoxCount_fg_of_le_91fc7dd1e851
-- name    : P2M_GroundTheory_Heights__Heights_Targets_NumberFieldBoxCount_fg_of_le_91fc7dd1e851
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:17:26.47226+00:00
-- url     : https://prove2.me/theorems/4259f3d5-b8df-5c89-a8a5-d199d13546bf
-- title:
--   P2 M Ground Theory Heights  Heights Targets Number Field Box Count fg of le 91fc7dd1e851: P2 M Ground Theory Heights  Heights Targets Number Field Box Count fg of le 91fc7dd1e851
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Number Field Box Count fg of le 91fc7dd1e851 construction uses the P2 M Ground Theory Heights  Heights Targets Number Field Box Count fg of le 91fc7dd1e851 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PNumberFieldBoxCount.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PNumberFieldBoxCount.lean#L29-L33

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

theorem P2M_GroundTheory_Heights__Heights_Targets_NumberFieldBoxCount_fg_of_le_91fc7dd1e851 {G : Type*} [AddCommGroup G] {H K : AddSubgroup G} (hK : K.FG) (hHK : H ≤ K) : H.FG := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«NumberFieldBoxCount».«fg_of_le» := P2M_GroundTheory_Heights__Heights_Targets_NumberFieldBoxCount_fg_of_le_91fc7dd1e851
