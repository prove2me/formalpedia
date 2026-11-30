-- Prove2me | Theorems.hex_02.hex_37.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_centredPrimitive_one_054815d87fae
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_centredPrimitive_one_054815d87fae
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:15:48.990924+00:00
-- url     : https://prove2.me/theorems/02370234-7a5a-53df-a1be-c52a7f609bcb
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form centred Primitive one 054815d87fae: P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form centred Prim
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form centred Primitive one 054815d87fae construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form centred Primitive one 054815d87fae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L190-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L190-L195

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_centredPrimitive_one_054815d87fae (a : ℕ) :
    ∫ t in (-1 : ℝ)..1, (t ^ a - uniformMean (fun t : ℝ => t ^ a)) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«FibreConstantClosedForm».«centredPrimitive_one» := P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_centredPrimitive_one_054815d87fae
