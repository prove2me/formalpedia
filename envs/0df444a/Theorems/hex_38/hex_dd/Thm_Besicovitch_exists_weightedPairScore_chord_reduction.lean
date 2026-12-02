-- Prove2me | Theorems.hex_38.hex_dd.Thm_Besicovitch_exists_weightedPairScore_chord_reduction
-- name    : Besicovitch.exists_weightedPairScore_chord_reduction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:55:36.167186+00:00
-- url     : https://prove2.me/theorems/38ddf3fc-2439-5db8-8d54-7fe204626a49
-- title:
--   Besicovitch: exists weighted Pair Score chord reduction
-- statement:
--   Both sibling pairs reduce to endpoint-length chords without lowering the weighted score.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/WeightedReduction.lean#L137-L159
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/WeightedReduction.lean#L137-L159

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

theorem Besicovitch.exists_weightedPairScore_chord_reduction (e : E) {c lambda mu : ℝ}
    {p₁ p₂ w₁ w₂ : E} (hc : 1 < c)
    (hp₁ : ‖p₁‖ ≤ 1) (hw₁ : ‖w₁‖ ≤ 1)
    (hp : c ≤ ‖p₁ - p₂‖) (hw : c ≤ ‖w₁ - w₂‖)
    (hmu : 0 ≤ mu) (hpenalty : 2 + mu ≤ weightedSecondPenalty c lambda mu) :
    ∃ p₂' w₂' : E,
      ‖p₁ - p₂'‖ = c ∧ ‖w₁ - w₂'‖ = c ∧
      ‖p₂'‖ ≤ ‖p₂‖ ∧ ‖w₂'‖ ≤ ‖w₂‖ ∧
      weightedPairScore e c lambda mu p₁ p₂ w₁ w₂ ≤
        weightedPairScore e c lambda mu p₁ p₂' w₁ w₂' := by sorry
