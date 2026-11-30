-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise723.untagState_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:37:34.516808+00:00
-- url     : https://prove2.me/submissions/024a04e3-457b-4263-a41d-d3b37b8c108a

import Definitions.hex_b5.hex_0c.Def_Scott1980_Neighborhood_Example78
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_d1.hex_69.Def_Scott1980_Neighborhood_Exercise514
import Definitions.hex_a0.hex_50.Def_Scott1980_Neighborhood_Exercise723
import Theorems.hex_77.hex_b9.Thm_Scott1980_Neighborhood_Exercise723_untagStep_iter_spec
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
namespace Scott1980.Neighborhood.Exercise723
theorem _root_.solution (c : ℕ) :
    untagState c = Nat.pair (untagRef c).2
      (Nat.pair 1 (Nat.pair ((untagRef c).1.foldl (fun acc x => Nat.pair x acc + 1) 0)
        (untagRef c).2)) :=
  untagStep_iter_spec c c 0 0 (le_refl c)
end Scott1980.Neighborhood.Exercise723
