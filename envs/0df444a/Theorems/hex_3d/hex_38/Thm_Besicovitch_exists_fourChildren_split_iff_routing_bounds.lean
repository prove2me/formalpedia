-- Prove2me | Theorems.hex_3d.hex_38.Thm_Besicovitch_exists_fourChildren_split_iff_routing_bounds
-- name    : Besicovitch.exists_fourChildren_split_iff_routing_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:56:08.252586+00:00
-- url     : https://prove2.me/theorems/3d38f116-f829-5a92-95b0-d3a7ac2ca73f
-- title:
--   Besicovitch: exists four Children split iff routing bounds
-- statement:
--   Exact threshold form of the two-by-two split minimax formula.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/FourChildren.lean#L381-L407
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/FourChildren.lean#L381-L407

module
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_42.hex_9e.Def_Besicovitch_SixPoint_FourChildren
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]

theorem Besicovitch.exists_fourChildren_split_iff_routing_bounds
    {L M T B11 B12 B21 B22 : ℝ} (hL : L ≤ 2) (hM : M ≤ 2) :
    (∃ x y : ℝ, L - 1 ≤ x ∧ x ≤ 1 ∧ M - 1 ≤ y ∧ y ≤ 1 ∧
      fourChildrenSplitDiameter L M x y B11 B12 B21 B22 ≤ T) ↔
      2 * L ≤ T ∧ 2 * M ≤ T ∧
      L + M + B11 - 2 ≤ T ∧ L + M + B12 - 2 ≤ T ∧
      L + M + B21 - 2 ≤ T ∧ L + M + B22 - 2 ≤ T ∧
      L + M + L - 2 + B11 + B12 ≤ 2 * T ∧
      L + M + L - 2 + B21 + B22 ≤ 2 * T ∧
      L + M + M - 2 + B11 + B21 ≤ 2 * T ∧
      L + M + M - 2 + B12 + B22 ≤ 2 * T ∧
      L + M + B11 + B22 ≤ 2 * T ∧ L + M + B12 + B21 ≤ 2 * T := by sorry
