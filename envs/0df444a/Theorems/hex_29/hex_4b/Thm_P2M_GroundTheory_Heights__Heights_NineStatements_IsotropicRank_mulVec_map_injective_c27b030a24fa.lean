-- Prove2me | Theorems.hex_29.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_IsotropicRank_mulVec_map_injective_c27b030a24fa
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_IsotropicRank_mulVec_map_injective_c27b030a24fa
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:48:57.854127+00:00
-- url     : https://prove2.me/theorems/294b166f-d77a-5e72-886e-05078a6a3d5c
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Isotropic Rank mul Vec map injective c27b030a24fa: P2 M Ground Theory Heights  Heights Nine Statements Isotropic Rank mul Vec map injective c27b030a
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Isotropic Rank mul Vec map injective c27b030a24fa construction uses the P2 M Ground Theory Heights  Heights Nine Statements Isotropic Rank mul Vec map injective c27b030a24fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PIsotropicRank.lean#L40-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PIsotropicRank.lean#L40-L52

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

theorem P2M_GroundTheory_Heights__Heights_NineStatements_IsotropicRank_mulVec_map_injective_c27b030a24fa {K L : Type*} [Field K] [Field L] {n r : ℕ} (σ : K →+* L)
    (M : Matrix (Fin n) (Fin r) K) (hM : Function.Injective M.mulVec) : Function.Injective (M.map σ).mulVec := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«IsotropicRank».«mulVec_map_injective» := P2M_GroundTheory_Heights__Heights_NineStatements_IsotropicRank_mulVec_map_injective_c27b030a24fa
