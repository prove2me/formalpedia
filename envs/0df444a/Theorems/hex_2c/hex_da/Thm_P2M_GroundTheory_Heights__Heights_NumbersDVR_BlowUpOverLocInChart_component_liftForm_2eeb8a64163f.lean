-- Prove2me | Theorems.hex_2c.hex_da.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocInChart_component_liftForm_2eeb8a64163f
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocInChart_component_liftForm_2eeb8a64163f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:16:42.678662+00:00
-- url     : https://prove2.me/theorems/2cda0c09-6573-5ce0-a88f-e14f6bb12253
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Over Loc In Chart component lift Form 2eeb8a64163f: P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Over Loc In Chart component lift For
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Over Loc In Chart component lift Form 2eeb8a64163f construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Over Loc In Chart component lift Form 2eeb8a64163f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpOverLocInChart.lean#L97-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpOverLocInChart.lean#L97-L123

import Mathlib
import Definitions.hex_40.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocFiniteCut
import Definitions.hex_99.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpModel
import Definitions.hex_6d.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingMem
import Definitions.hex_50.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocInChart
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
noncomputable section
universe u
open GroundTheory.Heights₂.Heights.NumbersDVR.BlowUpOverLocInChart
variable {K : Type} [DecidableEq K] {ι : K → Type} {J : Type} {R : Type*} [CommRing R]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocInChart_component_liftForm_2eeb8a64163f (g : MRing ι R) (c : K → ℕ) :
    weightedHomogeneousComponent (blockWeight (extIdx ι J)) (liftMDeg c) (liftForm g) =
      liftForm (weightedHomogeneousComponent (blockWeight ι) c g) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«BlowUpOverLocInChart».«component_liftForm» := P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocInChart_component_liftForm_2eeb8a64163f
