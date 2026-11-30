-- Prove2me | Theorems.hex_34.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_abs_centred_pow_le_624d31eea4aa
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_abs_centred_pow_le_624d31eea4aa
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:14:38.718987+00:00
-- url     : https://prove2.me/theorems/34fddffd-70a7-4eb6-ba66-45da288b7e27
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form abs centred pow le 624d31eea4aa: P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form abs centred pow
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form abs centred pow le 624d31eea4aa construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form abs centred pow le 624d31eea4aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L169-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L169-L178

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_abs_centred_pow_le_624d31eea4aa (a : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖x ^ a - uniformMean (fun t : ℝ => t ^ a)‖ ≤ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«FibreConstantClosedForm».«abs_centred_pow_le» := P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_abs_centred_pow_le_624d31eea4aa
