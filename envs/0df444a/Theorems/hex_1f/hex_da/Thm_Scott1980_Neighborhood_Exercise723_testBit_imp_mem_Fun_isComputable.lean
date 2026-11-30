-- Prove2me | Theorems.hex_1f.hex_da.Thm_Scott1980_Neighborhood_Exercise723_testBit_imp_mem_Fun_isComputable
-- name    : Scott1980.Neighborhood.Exercise723.testBit_imp_mem_Fun_isComputable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:17:22.973388+00:00
-- url     : https://prove2.me/theorems/1fdadaec-a4f1-5a9b-bee3-dc0453274faf
-- title:
--   Exercise723: test Bit imp mem Fun is Computable
-- statement:
--   **The implication guarding a single bit of `nbhd k`'s excluded set is recursively decidable,
--   jointly in `(j,n,m,k)`.** Packed `(j,((n,m),k))`-style.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise723.lean#L1188-L1210
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise723.lean#L1188-L1210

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

theorem Scott1980.Neighborhood.Exercise723.testBit_imp_mem_Fun_isComputable :
    RecDecidable (fun w : ℕ => w.unpair.2.unpair.2.testBit w.unpair.1 = true →
      w.unpair.1 ∈ Fun (nbhd w.unpair.2.unpair.1.unpair.1)ᶜ (nbhd w.unpair.2.unpair.1.unpair.2)ᶜ) := by sorry
