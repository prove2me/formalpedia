-- Prove2me | solution 1 for Scott1980.Neighborhood.primrec_firstElemCode
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:09:40.843125+00:00
-- url     : https://prove2.me/submissions/53c5fad2-bbf1-438d-bd16-e7a175c93c16

import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp
import Theorems.hex_7a.hex_00.Thm_Domain_Recursive_primrec_pred


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem
namespace Scott1980.Neighborhood
theorem _root_.solution : Nat.Primrec firstElemCode :=
  Nat.Primrec.left.comp primrec_pred
end Scott1980.Neighborhood
