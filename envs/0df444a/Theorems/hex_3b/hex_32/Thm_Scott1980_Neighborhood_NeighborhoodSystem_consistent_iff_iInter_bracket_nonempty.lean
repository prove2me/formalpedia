-- Prove2me | Theorems.hex_3b.hex_32.Thm_Scott1980_Neighborhood_NeighborhoodSystem_consistent_iff_iInter_bracket_nonempty
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.consistent_iff_iInter_bracket_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:35.8832+00:00
-- url     : https://prove2.me/theorems/3b328de7-c2f7-5bea-a273-2c3fe2bcfb2d
-- title:
--   Neighborhood System: consistent iff i Inter bracket nonempty
-- statement:
--   **Exercise 1.21 — consistency `⟺ ⋂_{i<n} [Xᵢ] ≠ ∅`.** The literal form of Scott's
--   equivalence: `⟨Xᵢ⟩` is consistent iff there is a filter lying in every `[Xᵢ]` (`i < n`). `→`
--   uses upward closure along `⋂_{i<n} Xᵢ ⊆ Xᵢ`; `←` uses `Element.mem_interUpTo`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise121.lean#L111-L119
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise121.lean#L111-L119

import Definitions.hex_35.hex_fd.Def_Scott1980_Neighborhood_Theorem110
import Definitions.hex_23.hex_91.Def_Scott1980_Neighborhood_Exercise121
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.consistent_iff_iInter_bracket_nonempty (X : ℕ → Set α) {n : ℕ}
    (hX : ∀ i, i < n → V.mem (X i)) :
    V.Consistent X n ↔ ∃ x : V.Element, ∀ i, i < n → x ∈ V.bracket (X i) := by sorry
