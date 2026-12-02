-- Prove2me | Theorems.hex_44.hex_37.Thm_Besicovitch_weightedPairScore_swap
-- name    : Besicovitch.weightedPairScore_swap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:53:41.923609+00:00
-- url     : https://prove2.me/theorems/4437a38b-900d-5073-93e8-bd322865340c
-- title:
--   Besicovitch: weighted Pair Score swap
-- statement:
--   The weighted score is symmetric in its two sibling pairs.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/WeightedReduction.lean#L113-L123
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/WeightedReduction.lean#L113-L123

module
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry
public import Mathlib.Topology.Order.IntermediateValue
public import Definitions.hex_ea.hex_93.Def_Besicovitch_SixPoint_WeightedReduction
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Set
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
omit [NormedSpace ℝ E]

theorem Besicovitch.weightedPairScore_swap (e : E) (c lambda mu : ℝ) (p₁ p₂ w₁ w₂ : E) :
    weightedPairScore e c lambda mu p₁ p₂ w₁ w₂ =
      weightedPairScore e c lambda mu w₁ w₂ p₁ p₂ := by sorry
