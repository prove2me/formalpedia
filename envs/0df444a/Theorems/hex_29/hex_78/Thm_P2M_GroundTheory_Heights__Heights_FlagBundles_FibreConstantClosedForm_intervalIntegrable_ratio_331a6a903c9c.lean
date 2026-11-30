-- Prove2me | Theorems.hex_29.hex_78.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_intervalIntegrable_ratio_331a6a903c9c
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_intervalIntegrable_ratio_331a6a903c9c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:15:53.671132+00:00
-- url     : https://prove2.me/theorems/297835c7-b426-537f-b289-c6928a32ff68
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form interval Integrable ratio 331a6a903c9c: P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form interval
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form interval Integrable ratio 331a6a903c9c construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form interval Integrable ratio 331a6a903c9c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L220-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L220-L237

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_intervalIntegrable_ratio_331a6a903c9c (a b : ℕ) :
    IntervalIntegrable (fun c : ℝ => centredPrimitive (Polynomial.X ^ a) c *
      centredPrimitive (Polynomial.X ^ b) c / (1 - c ^ 2)) volume (-1) 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«FibreConstantClosedForm».«intervalIntegrable_ratio» := P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_intervalIntegrable_ratio_331a6a903c9c
