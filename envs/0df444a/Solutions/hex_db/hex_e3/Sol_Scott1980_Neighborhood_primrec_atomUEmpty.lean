-- Prove2me | solution 1 for Scott1980.Neighborhood.primrec_atomUEmpty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:17:41.604305+00:00
-- url     : https://prove2.me/submissions/1536ca1b-e106-42a2-a810-1bd6867fc83a

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
import Theorems.hex_c6.hex_3e.Thm_Scott1980_Neighborhood_primrec_datomDec
import Theorems.hex_82.hex_40.Thm_Scott1980_Neighborhood_primrec_atomUPos
import Theorems.hex_ca.hex_27.Thm_Scott1980_Neighborhood_primrec_atomUNeg
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)
namespace Scott1980.Neighborhood
theorem _root_.solution : Nat.Primrec (fun t : ℕ => atomUEmpty P t.unpair.1 t.unpair.2) :=
  ((primrec_datomDec P).comp ((primrec_atomUPos P).pair (primrec_atomUNeg P))).of_eq
    fun _ => rfl
end Scott1980.Neighborhood
