-- Prove2me | Theorems.hex_40.hex_04.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_genIndex_eq_of_le_2ae9cad02e92
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_genIndex_eq_of_le_2ae9cad02e92
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:44:34.286138+00:00
-- url     : https://prove2.me/theorems/40041035-d752-5208-a3a0-58c5f16f66ca
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements gen Index eq of le 2ae9cad02e92: P2 M Ground Theory Heights  Heights Nine Statements gen Index eq of le 2ae9cad02e92
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements gen Index eq of le 2ae9cad02e92 construction uses the P2 M Ground Theory Heights  Heights Nine Statements gen Index eq of le 2ae9cad02e92 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PDifferentLatIndex.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PDifferentLatIndex.lean#L13-L21

import Mathlib
import Definitions.hex_21.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_DifferentLatIndex
import Definitions.hex_5d.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PTorusIndex
import Definitions.hex_fa.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_DiffLatStep
import Definitions.hex_ee.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PDifferentLatIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open NumberField GroundTheory.Heights₂.Heights.LowerBoundFree

theorem P2M_GroundTheory_Heights__Heights_NineStatements_genIndex_eq_of_le_2ae9cad02e92 {G : Type*} [AddCommGroup G] {W P Q : AddSubgroup G} (hWP : W ≤ P) (hWQ : W ≤ Q)
    (hQ : W.relIndex Q ≠ 0) : genIndex P Q = (W.relIndex P : ℝ) / (W.relIndex Q) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«genIndex_eq_of_le» := P2M_GroundTheory_Heights__Heights_NineStatements_genIndex_eq_of_le_2ae9cad02e92
