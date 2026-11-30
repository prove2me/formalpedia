-- Prove2me | Theorems.hex_1e.hex_0d.Thm_Scott1980_Neighborhood_Exercise717_primrec_gStep
-- name    : Scott1980.Neighborhood.Exercise717.primrec_gStep
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:25:43.915937+00:00
-- url     : https://prove2.me/theorems/1e0d1b16-c283-5d8b-80d3-e8209a4dbd97
-- title:
--   Exercise717: primrec g Step
-- statement:
--   The certificate step is primitive recursive (when the underlying functions are).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise717Part2.lean#L409-L477
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise717Part2.lean#L409-L477

import Definitions.hex_8b.hex_48.Def_Scott1980_Neighborhood_Exercise717
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_6d.hex_ed.Def_Scott1980_Neighborhood_Proposition77
import Definitions.hex_37.hex_2c.Def_Scott1980_Neighborhood_Exercise717Part2
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap Example61 Exercise510 Proposition77
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
open Scott1980.Neighborhood.Exercise717
variable {u : ApproximableMap D E} {v : ApproximableMap (prod E E) E}
variable (fe fU fV : ℕ → ℕ) (mIdx : ℕ)

theorem Scott1980.Neighborhood.Exercise717.primrec_gStep (hfe : Nat.Primrec fe) (hfU : Nat.Primrec fU) (hfV : Nat.Primrec fV) :
    Nat.Primrec (gStep fe fU fV mIdx) := by sorry
