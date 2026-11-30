-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise516.tElt_unfold
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:41:50.687262+00:00
-- url     : https://prove2.me/submissions/2bf23d40-25f3-480c-adee-a4a841b928db

import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
import Mathlib.Data.Nat.Bits
import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
import Theorems.hex_b1.hex_31.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_comp
import Theorems.hex_6e.hex_51.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_fixElement
import Theorems.hex_0c.hex_0b.Thm_Scott1980_Neighborhood_toElementMap_paired


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419
namespace Scott1980.Neighborhood.Exercise516
theorem _root_.solution :
    (consMap false).toElementMap
        (mergeMap.toElementMap (pair (negMap.toElementMap tElt) (tailMap.toElementMap tElt)))
      = tElt := by
  have h := toElementMap_fixElement tmOp
  rw [tmOp, toElementMap_comp, toElementMap_comp, toElementMap_paired] at h
  exact h
end Scott1980.Neighborhood.Exercise516
