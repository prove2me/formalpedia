-- Prove2me | Theorems.hex_2d.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagModelJoinLeftAlt_assocDeg_pullDeg_5de5dd3e71c4
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagModelJoinLeftAlt_assocDeg_pullDeg_5de5dd3e71c4
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:03:24.863195+00:00
-- url     : https://prove2.me/theorems/2df90cdf-c0de-543e-a1f6-76d5e7d96cd2
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Flag Model Join Left Alt assoc Deg pull Deg 5de5dd3e71c4: P2 M Ground Theory Heights  Heights Numbers DVR Flag Model Join Left Alt assoc Deg pull Deg 5d
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Flag Model Join Left Alt assoc Deg pull Deg 5de5dd3e71c4 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Flag Model Join Left Alt assoc Deg pull Deg 5de5dd3e71c4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagModelJoinLeft.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagModelJoinLeft.lean#L17-L20

import Mathlib
import Definitions.hex_60.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ExSub
import Definitions.hex_3f.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsTerTail
import Definitions.hex_85.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisSide
import Definitions.hex_27.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsMoreBis
import Definitions.hex_b7.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFlagModelJoinLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
open IndefiniteRowSideFullHecke.NumbersDVR.Bundles (joinCoord pullDeg liftVar assocDeg assocVar FlagModel)
open GroundTheory.Heights₂.Heights.NumbersDVR.FlagModelJoinLeftAlt
variable {K K' K₂ : Type} {ι : K → Type} {ι' : K' → Type} {ι₂ : K₂ → Type}

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagModelJoinLeftAlt_assocDeg_pullDeg_5de5dd3e71c4 (a : K → ℤ) :
    assocDeg (K₂ := K₂) (pullDeg (K' := K') a) = pullDeg (K' := K' ⊕ K₂) a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«FlagModelJoinLeftAlt».«assocDeg_pullDeg» := P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagModelJoinLeftAlt_assocDeg_pullDeg_5de5dd3e71c4
