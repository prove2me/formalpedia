-- Prove2me | Theorems.hex_03.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_abs_centredPrimitive_le_right_7b895c38edf3
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_abs_centredPrimitive_le_right_7b895c38edf3
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:15:48.40084+00:00
-- url     : https://prove2.me/theorems/03cb39ca-53df-53eb-ad76-cc477dc72b30
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form abs centred Primitive le right 7b895c38edf3: P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form abs
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form abs centred Primitive le right 7b895c38edf3 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form abs centred Primitive le right 7b895c38edf3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L197-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L197-L209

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_abs_centredPrimitive_le_right_7b895c38edf3 (a : ℕ) {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    |centredPrimitive (Polynomial.X ^ a) c| ≤ 2 * (1 - c) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«FibreConstantClosedForm».«abs_centredPrimitive_le_right» := P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_abs_centredPrimitive_le_right_7b895c38edf3
