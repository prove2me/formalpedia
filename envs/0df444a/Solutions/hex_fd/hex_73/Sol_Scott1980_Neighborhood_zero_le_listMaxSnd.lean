-- Prove2me | solution 1 for Scott1980.Neighborhood.zero_le_listMaxSnd
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T00:10:01.201727+00:00
-- url     : https://prove2.me/submissions/d9daa033-2240-4f83-bb37-ffb881f8037f

import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
import Definitions.hex_de.hex_d3.Def_Scott1980_Neighborhood_Exercise812e
import Definitions.hex_b6.hex_d1.Def_Scott1980_Neighborhood_UBisection2
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem solution (L : List (ℚ × ℚ)) : 0 ≤ listMaxSnd L := by
  have hgen : ∀ (xs : List (ℚ × ℚ)) (seed : ℚ),
      seed ≤ xs.foldl (fun acc p => max acc p.2) seed := by
    intro xs
    induction xs with
    | nil => intro seed; exact le_refl seed
    | cons a l ih =>
      intro seed
      rw [List.foldl_cons]
      exact (le_max_left seed a.2).trans (ih (max seed a.2))
  exact hgen L 0
