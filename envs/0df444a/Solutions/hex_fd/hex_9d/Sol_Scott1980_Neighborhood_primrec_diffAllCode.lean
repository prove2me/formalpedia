-- Prove2me | solution 1 for Scott1980.Neighborhood.primrec_diffAllCode
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:43:22.826139+00:00
-- url     : https://prove2.me/submissions/70d84f31-85fb-48e4-96ce-a56f64cb1c00

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
import Theorems.hex_55.hex_8d.Thm_Scott1980_Neighborhood_primrec_diffAllStep
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp
import Theorems.hex_ed.hex_53.Thm_Domain_Recursive_primrec_foldCode


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
namespace Scott1980.Neighborhood
theorem _root_.solution : Nat.Primrec (fun t : ℕ => diffAllCode t.unpair.1 t.unpair.2) :=
  (primrec_foldCode primrec_diffAllStep (Nat.Primrec.const 0)
    (Nat.Primrec.succ.comp (Nat.Primrec.left.pair (Nat.Primrec.const 0)))
    Nat.Primrec.right).of_eq fun _ => rfl
end Scott1980.Neighborhood
