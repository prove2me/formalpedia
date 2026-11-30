-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise824.aOp_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:26:24.186473+00:00
-- url     : https://prove2.me/submissions/fa1e4bcb-8b7c-4c67-9aed-afda05d5ef30

import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_94.hex_3a.Def_Scott1980_Neighborhood_Exercise824
import Theorems.hex_9f.hex_3c.Thm_Scott1980_Neighborhood_Exercise824_iterElem_succ_pair
import Theorems.hex_e6.hex_e7.Thm_Scott1980_Neighborhood_Exercise824_iterElem_pair_eq_pair
import Theorems.hex_0c.hex_0b.Thm_Scott1980_Neighborhood_toElementMap_paired


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6 Exercise823
open Scott1980.Neighborhood.Exercise824
variable {α : Type} {E : NeighborhoodSystem α}
namespace Scott1980.Neighborhood.Exercise824
theorem _root_.solution (s t : ApproximableMap (PairSpace (E := E)) (funSpace E E)) (n : ℕ) :
    aOp s t (n + 1) = binOp s (aOp s t n) (bOp s t n) := by
  show toApproxMap ((paired s t).iterElem (n + 1)).fst
      = toApproxMap (s.toElementMap (pair (toFilter (aOp s t n)) (toFilter (bOp s t n))))
  rw [iterElem_succ_pair, toElementMap_paired, fst_pair, iterElem_pair_eq_pair]
end Scott1980.Neighborhood.Exercise824
