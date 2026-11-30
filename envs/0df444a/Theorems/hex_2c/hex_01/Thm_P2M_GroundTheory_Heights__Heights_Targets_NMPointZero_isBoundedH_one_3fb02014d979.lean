-- Prove2me | Theorems.hex_2c.hex_01.Thm_P2M_GroundTheory_Heights__Heights_Targets_NMPointZero_isBoundedH_one_3fb02014d979
-- name    : P2M_GroundTheory_Heights__Heights_Targets_NMPointZero_isBoundedH_one_3fb02014d979
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:52:24.05162+00:00
-- url     : https://prove2.me/theorems/2c015680-59f8-5421-ada8-bdd895a3cbbd
-- title:
--   P2 M Ground Theory Heights  Heights Targets NMPoint Zero is Bounded H one 3fb02014d979: P2 M Ground Theory Heights  Heights Targets NMPoint Zero is Bounded H one 3fb02014d979
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets NMPoint Zero is Bounded H one 3fb02014d979 construction uses the P2 M Ground Theory Heights  Heights Targets NMPoint Zero is Bounded H one 3fb02014d979 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/ArithNMInhabitants.lean#L34-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/ArithNMInhabitants.lean#L34-L50

import Mathlib
import Definitions.hex_05.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StArithNMSmallSection
import Definitions.hex_1d.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StArithNMLift
import Definitions.hex_bc.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StAmpleOnModelRestrict
import Definitions.hex_46.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Reading
import Definitions.hex_73.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_ArithNMInhabitants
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.NMPointZero

theorem P2M_GroundTheory_Heights__Heights_Targets_NMPointZero_isBoundedH_one_3fb02014d979 :
    IsBoundedH (Geo.mCoordIdeal (ι := blockIdx fun _ : Unit ↦ 0) unitPoint) unitPoint
      (GroundTheory.Heights₂.Heights.Inter.hermZpow line ((1 : ℕ) : ℤ)) 1 (1 / 2) 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«NMPointZero».«isBoundedH_one» := P2M_GroundTheory_Heights__Heights_Targets_NMPointZero_isBoundedH_one_3fb02014d979
