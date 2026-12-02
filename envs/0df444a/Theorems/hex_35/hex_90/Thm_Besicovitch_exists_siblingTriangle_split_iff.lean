-- Prove2me | Theorems.hex_35.hex_90.Thm_Besicovitch_exists_siblingTriangle_split_iff
-- name    : Besicovitch.exists_siblingTriangle_split_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:58:04.927029+00:00
-- url     : https://prove2.me/theorems/359088dd-c015-5250-94e1-41e007bde44e
-- title:
--   Besicovitch: exists sibling Triangle split iff
-- statement:
--   Exact threshold form of the one-dimensional sibling-triangle minimax.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/SiblingTriangle.lean#L626-L672
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/SiblingTriangle.lean#L626-L672

module
public import Definitions.hex_74.hex_f6.Def_Besicovitch_SixPoint_CanonicalTriangle
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_e8.hex_b1.Def_Besicovitch_SixPoint_SiblingTriangle
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]

theorem Besicovitch.exists_siblingTriangle_split_iff
    {L M T : ℝ} {leftReach rightReach : SixPointLabel → ℝ} (hL : L ≤ 2) :
    (∃ x : ℝ, L - 1 ≤ x ∧ x ≤ 1 ∧
      siblingTriangleSplitDiameter L M x leftReach rightReach ≤ T) ↔
      2 * L ≤ T ∧ 2 * M ≤ T ∧
      (∀ label, L - 1 + leftReach label ≤ T) ∧
      (∀ label, L - 1 + rightReach label ≤ T) ∧
      (∀ leftLabel rightLabel,
        L + leftReach leftLabel + rightReach rightLabel ≤ 2 * T) := by sorry
