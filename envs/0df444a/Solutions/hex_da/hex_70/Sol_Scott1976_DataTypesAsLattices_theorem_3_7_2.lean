-- Prove2me | solution 2 for Scott1976.DataTypesAsLattices.theorem_3_7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:01:13.769121+00:00
-- url     : https://prove2.me/submissions/f352d9ff-fb7e-4416-9f94-41dcc7392567

import Definitions.hex_1b.hex_0b.Def_Scott1976_DataTypesAsLattices_Computability
import Definitions.hex_13.hex_42.Def_Scott1976_DataTypesAsLattices_Enumeration
set_option autoImplicit true
open Scott1976 Scott1976.DataTypesAsLattices
theorem solution :
    Lcomb = graph (fun x => funOf (funOf x (ofNat 1)) (funOf x (ofNat 2))) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
