-- Prove2me | Theorems.hex_06.hex_4d.Thm_Scott1980_Neighborhood_NeighborhoodSystem_le_iff_isOpen_imp
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.le_iff_isOpen_imp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:41.246985+00:00
-- url     : https://prove2.me/theorems/064d9368-79e8-575f-9669-4f99f144e4af
-- title:
--   Neighborhood System: le iff is Open imp
-- statement:
--   **Exercise 1.22, condition (iii).** The approximation order is recovered from the topology:
--   `x ⊑ y` iff every open set containing `x` also contains `y`.
--
--   * `→` is upward closure of opens (`isOpen_isUpperSet`);
--   * `←` tests against the open basic neighbourhood `[X]` for each `X ∈ x`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise122.lean#L134-L140
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise122.lean#L134-L140

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Topology.Inseparable
import Definitions.hex_16.hex_43.Def_Scott1980_Neighborhood_Exercise122
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.le_iff_isOpen_imp (x y : V.Element) :
    x ≤ y ↔ ∀ U : Set V.Element, IsOpen U → x ∈ U → y ∈ U := by sorry
