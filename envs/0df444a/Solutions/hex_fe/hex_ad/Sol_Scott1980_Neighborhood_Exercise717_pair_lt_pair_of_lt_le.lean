-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise717.pair_lt_pair_of_lt_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:23:40.62521+00:00
-- url     : https://prove2.me/submissions/d1d8e4d1-929d-4f68-9e32-a58a731d8a4e

import Definitions.hex_8b.hex_48.Def_Scott1980_Neighborhood_Exercise717
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_6d.hex_ed.Def_Scott1980_Neighborhood_Proposition77
import Definitions.hex_37.hex_2c.Def_Scott1980_Neighborhood_Exercise717Part2
import Theorems.hex_44.hex_08.Thm_Scott1980_Neighborhood_Exercise717_pair_lt_pair_left
import Theorems.hex_34.hex_a5.Thm_Scott1980_Neighborhood_Exercise717_pair_le_pair_right
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap Example61 Exercise510 Proposition77
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
open Scott1980.Neighborhood.Exercise717
variable {u : ApproximableMap D E} {v : ApproximableMap (prod E E) E}
namespace Scott1980.Neighborhood.Exercise717
theorem _root_.solution {a c b d : ℕ} (hac : a < c) (hbd : b ≤ d) :
    Nat.pair a b < Nat.pair c d :=
  lt_of_lt_of_le (pair_lt_pair_left hac) (pair_le_pair_right hbd)
end Scott1980.Neighborhood.Exercise717
