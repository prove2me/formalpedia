-- Prove2me | Theorems.hex_47.hex_ce.Thm_Scott1980_Neighborhood_ExampleB_sigmaElt_nil
-- name    : Scott1980.Neighborhood.ExampleB.sigmaElt_nil
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:49:10.71878+00:00
-- url     : https://prove2.me/theorems/47ce1459-687a-534b-b31a-01d750a26079
-- title:
--   Example B: sigma Elt nil
-- statement:
--   **Prepending the empty prefix fixes every element.** `Λx = x` — the identity case of
--   `sigmaElt`, matching `prepend_nil` on neighbourhoods.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/ExampleB.lean#L235-L243
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/ExampleB.lean#L235-L243

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Data.List.Infix
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood NeighborhoodSystem

theorem Scott1980.Neighborhood.ExampleB.sigmaElt_nil (x : B.Element) : sigmaElt [] x = x := by sorry
