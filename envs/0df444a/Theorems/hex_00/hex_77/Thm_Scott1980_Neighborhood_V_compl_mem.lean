-- Prove2me | Theorems.hex_00.hex_77.Thm_Scott1980_Neighborhood_V_compl_mem
-- name    : Scott1980.Neighborhood.V_compl_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:37:23.837968+00:00
-- url     : https://prove2.me/theorems/007786c4-432d-4953-92f5-0bca43ee7198
-- title:
--   Neighborhood: V compl mem
-- statement:
--   The Neighborhood construction uses the V compl mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813a.lean#L115-L120
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813a.lean#L115-L120

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_24.hex_ef.Def_Scott1980_Neighborhood_Exercise812g4
import Definitions.hex_3e.hex_30.Def_Scott1980_Neighborhood_Exercise813a
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem

theorem Scott1980.Neighborhood.V_compl_mem {X : Set ℕ} (hX : V.mem X) : Xᶜ = ∅ ∨ V.mem Xᶜ := by sorry
