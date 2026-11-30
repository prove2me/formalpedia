-- Prove2me | Theorems.hex_09.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_integral_snd_6dbcd5f79e4b
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_integral_snd_6dbcd5f79e4b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:14:37.193077+00:00
-- url     : https://prove2.me/theorems/09c3f9b0-3ee7-4d7c-97c7-b29abce7e0f7
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form integral snd 6dbcd5f79e4b: P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form integral snd 6dbcd5f7
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form integral snd 6dbcd5f79e4b construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form integral snd 6dbcd5f79e4b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L93-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L93-L102

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_8f.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PFibreConstantClosedForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial MeasureTheory Finset
open scoped InnerProductSpace
noncomputable section
open GroundTheory.Heights₂.Heights.FlagBundles.FibreConstantClosedForm

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_integral_snd_6dbcd5f79e4b (g : MvPolynomial (Fin 2) ℝ) (x : ℝ) :
    ∫ y in (-1 : ℝ)..1, eval ![x, y] g =
      ∑ d ∈ g.support, g.coeff d * x ^ d 0 * ∫ y in (-1 : ℝ)..1, y ^ d 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«FibreConstantClosedForm».«integral_snd» := P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_integral_snd_6dbcd5f79e4b
