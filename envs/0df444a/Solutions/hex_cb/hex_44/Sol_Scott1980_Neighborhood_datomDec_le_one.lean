-- Prove2me | solution 1 for Scott1980.Neighborhood.datomDec_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:57:06.438863+00:00
-- url     : https://prove2.me/submissions/15792f79-52f2-4382-be6f-084cbcca2537

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
import Theorems.hex_c5.hex_b6.Thm_Domain_Recursive_isOne_le_one


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)
namespace Scott1980.Neighborhood
theorem _root_.solution (n : ℕ) : datomDec P n ≤ 1 := by unfold datomDec; exact isOne_le_one _
end Scott1980.Neighborhood
