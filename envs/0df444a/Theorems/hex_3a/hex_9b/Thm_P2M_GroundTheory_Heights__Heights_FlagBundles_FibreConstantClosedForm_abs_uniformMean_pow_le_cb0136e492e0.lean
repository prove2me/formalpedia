-- Prove2me | Theorems.hex_3a.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_abs_uniformMean_pow_le_cb0136e492e0
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_abs_uniformMean_pow_le_cb0136e492e0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:15:47.719693+00:00
-- url     : https://prove2.me/theorems/3a9b03a8-2ec0-5d24-bfaf-54385c032564
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form abs uniform Mean pow le cb0136e492e0: P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form abs unifor
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form abs uniform Mean pow le cb0136e492e0 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form abs uniform Mean pow le cb0136e492e0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L158-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L158-L167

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_abs_uniformMean_pow_le_cb0136e492e0 (a : ℕ) : |uniformMean (fun t : ℝ => t ^ a)| ≤ 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«FibreConstantClosedForm».«abs_uniformMean_pow_le» := P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_abs_uniformMean_pow_le_cb0136e492e0
