-- Prove2me | solution 1 for Scott1980.Neighborhood.primrec_qNumN
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:09:13.095777+00:00
-- url     : https://prove2.me/submissions/07738d46-c1db-4cfb-8d78-eb506c420a81

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
namespace Scott1980.Neighborhood
theorem _root_.solution : Nat.Primrec qNumN := Nat.Primrec.right.comp Nat.Primrec.left
end Scott1980.Neighborhood
