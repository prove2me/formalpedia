-- Prove2me | Theorems.hex_44.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_IsotropicRank_nonempty_cmType_7515b62b778b
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_IsotropicRank_nonempty_cmType_7515b62b778b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:49:08.530194+00:00
-- url     : https://prove2.me/theorems/442ac6a0-5612-5c09-aecb-8da98d701350
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Isotropic Rank nonempty cm Type 7515b62b778b: P2 M Ground Theory Heights  Heights Nine Statements Isotropic Rank nonempty cm Type 7515b62b778b
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Isotropic Rank nonempty cm Type 7515b62b778b construction uses the P2 M Ground Theory Heights  Heights Nine Statements Isotropic Rank nonempty cm Type 7515b62b778b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PIsotropicRank.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PIsotropicRank.lean#L32-L38

import Mathlib
import Definitions.hex_34.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StIsotropicRank
import Definitions.hex_3b.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ShortIsotropic
import Definitions.hex_8f.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PIsotropicRank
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
open scoped Matrix
open GroundTheory.Heights₂.Heights.NineStatements.IsotropicRank

theorem P2M_GroundTheory_Heights__Heights_NineStatements_IsotropicRank_nonempty_cmType_7515b62b778b {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {Ψ : Type} [Fintype Ψ] {N j : ℕ}
    (A : HermDatum Em Ψ N j) : Nonempty Ψ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«IsotropicRank».«nonempty_cmType» := P2M_GroundTheory_Heights__Heights_NineStatements_IsotropicRank_nonempty_cmType_7515b62b778b
