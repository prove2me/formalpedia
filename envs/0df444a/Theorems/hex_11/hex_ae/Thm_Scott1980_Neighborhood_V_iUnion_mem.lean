-- Prove2me | Theorems.hex_11.hex_ae.Thm_Scott1980_Neighborhood_V_iUnion_mem
-- name    : Scott1980.Neighborhood.V_iUnion_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:12:35.427572+00:00
-- url     : https://prove2.me/theorems/11ae9082-feb3-5200-9e76-e957f12442a8
-- title:
--   Neighborhood: V i Union mem
-- statement:
--   **`V` is closed under finite (`Fintype`-indexed) unions**, as long as the result is
--   non-empty — mirrors `Definition87.lean`'s `U_iUnion_mem` verbatim.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812.lean#L304-L316
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812.lean#L304-L316

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.Combinatorics.Colex
import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem

theorem Scott1980.Neighborhood.V_iUnion_mem {ι : Type*} [Fintype ι] {f : ι → Set ℕ} (hf : ∀ i, f i = ∅ ∨ V.mem (f i))
    (hne : (⋃ i, f i).Nonempty) : V.mem (⋃ i, f i) := by sorry
