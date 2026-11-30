-- Prove2me | solution 1 for Scott1980.Neighborhood.atomUEmpty_eq_one_iff_genAtom
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:13:02.716533+00:00
-- url     : https://prove2.me/submissions/0dc948db-8b9c-40be-8ad9-0e571cb8b5ec

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
import Theorems.hex_95.hex_b4.Thm_Scott1980_Neighborhood_genAtom_atomUCode
import Theorems.hex_b8.hex_a4.Thm_Scott1980_Neighborhood_atomUEmpty_eq_one_iff

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)
namespace Scott1980.Neighborhood
theorem _root_.solution (n k : ℕ) :
    atomUEmpty P n k = 1 ↔ genAtom (idxSet (e P)) Set.univ (deltaOf k) n = ∅ := by
  rw [atomUEmpty_eq_one_iff, ← genAtom_atomUCode]
end Scott1980.Neighborhood
