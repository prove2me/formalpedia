-- Prove2me | Theorems.hex_1e.hex_8c.Thm_Scott1980_Neighborhood_Exercise723_untagVal_and_isComputable
-- name    : Scott1980.Neighborhood.Exercise723.untagVal_and_isComputable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:17:20.693837+00:00
-- url     : https://prove2.me/theorems/1e8cab23-6ebb-5ac5-9cdf-1dfec38e3306
-- title:
--   Exercise723: untag Val and is Computable
-- statement:
--   **`(c, j, m) ↦ untagVal c = j ∧ ∀i ∈ decodeList (untagList c), m.testBit i`.** Recursively
--   decidable, packed `(c,(j,m))`-style.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise723.lean#L1161-L1165
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise723.lean#L1161-L1165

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

theorem Scott1980.Neighborhood.Exercise723.untagVal_and_isComputable :
    RecDecidable (fun w : ℕ => untagVal w.unpair.1 = w.unpair.2.unpair.1 ∧
      ∀ i ∈ decodeList (untagList w.unpair.1), bitAt w.unpair.2.unpair.2 i = 1) := by sorry
