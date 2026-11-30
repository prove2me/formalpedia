-- Prove2me | Theorems.hex_14.hex_ea.Thm_Scott1980_Neighborhood_Exercise123_Y_prefix_consistent
-- name    : Scott1980.Neighborhood.Exercise123.Y_prefix_consistent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:44.703447+00:00
-- url     : https://prove2.me/theorems/14ea02b0-7cbf-5df0-a0bf-cb14b82f47a8
-- title:
--   Exercise123: Y prefix consistent
-- statement:
--   **Exercise 1.23 — the hint.** For every `n`, the prefix `Y₀, …, Y_{n-1}` is consistent in
--   `𝒟`: its finite intersection is a neighbourhood, so it is its own common lower bound.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise123.lean#L163-L164
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise123.lean#L163-L164

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_8d.hex_59.Def_Scott1980_Neighborhood_Exercise123
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise123
open NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α) (enum : ℕ → Set α) [DecidablePred V.mem]
variable (henum : ∀ n, V.mem (enum n))
include henum

theorem Scott1980.Neighborhood.Exercise123.Y_prefix_consistent (n : ℕ) : V.Consistent (Y V enum) n := by sorry
