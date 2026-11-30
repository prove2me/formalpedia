-- Prove2me | Theorems.hex_17.hex_d0.Thm_Scott1980_Neighborhood_sub_sub
-- name    : Scott1980.Neighborhood.sub_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:37:38.768504+00:00
-- url     : https://prove2.me/theorems/17d0d89c-4847-5de3-91cb-f63ce725607a
-- title:
--   Neighborhood: sub sub
-- statement:
--   **`sub` is idempotent: `sub (sub f) = sub f`** (sharper than Scott's stated `sub(f) ⊆
--   sub(sub(f))`, Theorem 8.6's projection clause for `sub` itself). Both sides are
--   `retractionOfSubsystem` of the *same* subsystem `fixedNbhd f` (`fixedNbhd_sub`), so they coincide
--   as maps, not merely as an inclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86.lean#L141-L144
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86.lean#L141-L144

import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
import Definitions.hex_fa.hex_3f.Def_Scott1980_Neighborhood_Proposition611
import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.sub_sub (f : ApproximableMap E E) : sub (sub f) = sub f := by sorry
