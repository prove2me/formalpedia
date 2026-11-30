-- Prove2me | solution 1 for Scott1980.Neighborhood.primrec_qDen
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:09:17.522248+00:00
-- url     : https://prove2.me/submissions/3af4d723-012a-4ffd-8674-e5466ee0de80

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
namespace Scott1980.Neighborhood
theorem _root_.solution : Nat.Primrec qDen :=
  Nat.Primrec.succ.comp Nat.Primrec.right
end Scott1980.Neighborhood
