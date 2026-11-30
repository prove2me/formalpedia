-- Prove2me | Theorems.hex_05.hex_aa.Thm_Scott1980_Neighborhood_generator_eq_levelSet
-- name    : Scott1980.Neighborhood.generator_eq_levelSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:34:50.916713+00:00
-- url     : https://prove2.me/theorems/05aa03f6-53d3-5316-8bdd-da82e5b146ea
-- title:
--   Neighborhood: generator eq level Set
-- statement:
--   Every `generator i` is a `V`-neighbourhood: `generator i = levelSet (i+1) M` for the bitmask
--   `M` selecting exactly the residues `< 2^(i+1)` whose own bit `i` is set.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813a.lean#L91-L97
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813a.lean#L91-L97

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_24.hex_ef.Def_Scott1980_Neighborhood_Exercise812g4
import Definitions.hex_3e.hex_30.Def_Scott1980_Neighborhood_Exercise813a
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem

theorem Scott1980.Neighborhood.generator_eq_levelSet (i : ℕ) :
    generator i = levelSet (i + 1) (bitmaskOf ((Finset.range (2 ^ (i + 1))).filter
      (fun ℓ => ℓ.testBit i))) := by sorry
