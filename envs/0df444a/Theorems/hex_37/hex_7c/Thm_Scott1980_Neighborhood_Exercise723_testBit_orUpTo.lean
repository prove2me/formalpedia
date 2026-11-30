-- Prove2me | Theorems.hex_37.hex_7c.Thm_Scott1980_Neighborhood_Exercise723_testBit_orUpTo
-- name    : Scott1980.Neighborhood.Exercise723.testBit_orUpTo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:14:03.454903+00:00
-- url     : https://prove2.me/theorems/377cc335-ef32-5d4d-bb14-754ea6713d76
-- title:
--   Exercise723: test Bit or Up To
-- statement:
--   **`orUpTo`'s bit-by-bit characterization.** Bit `k` of `orUpTo n m N` is set exactly when some
--   `a < N` is a set bit of `n` with `a ≤ k` and `k - a` a set bit of `m`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise723.lean#L251-L279
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise723.lean#L251-L279

import Definitions.hex_b5.hex_0c.Def_Scott1980_Neighborhood_Example78
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_d1.hex_69.Def_Scott1980_Neighborhood_Exercise514
import Definitions.hex_a0.hex_50.Def_Scott1980_Neighborhood_Exercise723
import Theorems.hex_b8.hex_d3.Thm_Scott1980_Neighborhood_Exercise514_Fun_mono
import Theorems.hex_80.hex_e1.Thm_Scott1980_Neighborhood_Exercise514_num_succ_left_gt
import Theorems.hex_ae.hex_e2.Thm_Scott1980_Neighborhood_Exercise514_tag_cons
import Theorems.hex_ad.hex_9d.Thm_Scott1980_Neighborhood_Exercise514_tag_injective
import Theorems.hex_21.hex_e7.Thm_Scott1980_Neighborhood_Exercise514_tag_nil
attribute [local simp] Scott1980.Neighborhood.Exercise514.tag_cons
attribute [local simp] Scott1980.Neighborhood.Exercise514.tag_nil


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise723
open Scott1980.Neighborhood Example78 NeighborhoodSystem Domain.Recursive
open Scott1980.Neighborhood.Exercise513 (tri num numP unnum nextCell numP_unnum)
open Scott1980.Neighborhood.Exercise514 (tag tag_nil tag_cons Fun Fun_mono entries
  num_succ_left_gt tag_injective)

theorem Scott1980.Neighborhood.Exercise723.testBit_orUpTo (n m : ℕ) : ∀ N k,
    (orUpTo n m N).testBit k = true ↔ ∃ a, a < N ∧ n.testBit a = true ∧ a ≤ k ∧ m.testBit (k - a) = true
  := by sorry
