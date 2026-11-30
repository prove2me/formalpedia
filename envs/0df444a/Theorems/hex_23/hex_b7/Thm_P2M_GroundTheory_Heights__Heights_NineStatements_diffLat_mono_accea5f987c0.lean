-- Prove2me | Theorems.hex_23.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_diffLat_mono_accea5f987c0
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_diffLat_mono_accea5f987c0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:26:07.190879+00:00
-- url     : https://prove2.me/theorems/23b76d76-acde-5ecf-bdc5-037c50c5912d
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements diff Lat mono accea5f987c0: P2 M Ground Theory Heights  Heights Nine Statements diff Lat mono accea5f987c0
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements diff Lat mono accea5f987c0 construction uses the P2 M Ground Theory Heights  Heights Nine Statements diff Lat mono accea5f987c0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/DiffLatFree.lean#L76-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/DiffLatFree.lean#L76-L78

import Mathlib
import Definitions.hex_21.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_DifferentLatIndex
import Definitions.hex_20.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PDifferentExtNorm
import Definitions.hex_30.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_DiffLatFree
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
open NumberField
variable {Em K : Type} [Field Em] [NumberField Em] [Field K] [NumberField K] {N ρ : ℕ}
omit [NumberField K]

theorem P2M_GroundTheory_Heights__Heights_NineStatements_diffLat_mono_accea5f987c0 (s : Em →+* K) {M M' : Submodule (𝓞 Em) (Fin N → Em)} (h : M ≤ M') :
    diffLat s M ≤ diffLat s M' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«diffLat_mono» := P2M_GroundTheory_Heights__Heights_NineStatements_diffLat_mono_accea5f987c0
