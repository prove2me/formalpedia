-- Prove2me | solution 1 for Scott1980.Neighborhood.decodeQPairList_singletonCode
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:03:19.180812+00:00
-- url     : https://prove2.me/submissions/1d0c6d75-4ec5-44f7-ac2a-9a73061ab312

import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
import Theorems.hex_15.hex_d4.Thm_Domain_Recursive_decodeList_succ
import Theorems.hex_0d.hex_04.Thm_Domain_Recursive_decodeList_zero


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem
namespace Scott1980.Neighborhood
theorem _root_.solution (v : ℕ) :
    decodeQPairList (Nat.pair v 0 + 1) = [decodeRatPair v] := by
  unfold decodeQPairList
  rw [decodeList_succ, unpair_pair_fst, unpair_pair_snd, decodeList_zero]
  rfl
end Scott1980.Neighborhood
