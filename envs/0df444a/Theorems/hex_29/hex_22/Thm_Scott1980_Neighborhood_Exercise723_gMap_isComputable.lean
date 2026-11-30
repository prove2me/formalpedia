-- Prove2me | Theorems.hex_29.hex_22.Thm_Scott1980_Neighborhood_Exercise723_gMap_isComputable
-- name    : Scott1980.Neighborhood.Exercise723.gMap_isComputable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:17:26.337278+00:00
-- url     : https://prove2.me/theorems/29227a61-090f-5a9f-b4eb-0a104cf417e5
-- title:
--   Exercise723: g Map is Computable
-- statement:
--   **`gMap` is computable.** The neighbourhood relation `gMap_rel_iff` reduces (via
--   `compl_nbhd_subset_Fun_iff`) to a bounded `∀j < k`, primitive recursive by
--   `testBit_imp_mem_Fun_isComputable`/`RecDecidable.bForall`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise723.lean#L1226-L1235
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise723.lean#L1226-L1235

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

theorem Scott1980.Neighborhood.Exercise723.gMap_isComputable :
    IsComputableMap (prodPresentation PNpres PNpres) PNpres gMap := by sorry
