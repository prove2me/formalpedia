-- Prove2me | Theorems.hex_3c.hex_b2.Thm_Scott1980_Neighborhood_Exercise123_filters_sequence_determined
-- name    : Scott1980.Neighborhood.Exercise123.filters_sequence_determined
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:51:01.330143+00:00
-- url     : https://prove2.me/theorems/3cb2dc03-2a6e-5e9e-8973-c630d48db3f0
-- title:
--   Exercise123: filters sequence determined
-- statement:
--   **Exercise 1.23 — "all filters can be determined by sequences".** In a countable system, every
--   filter `x` is the *limit family* of a sequence of neighbourhoods: take `sₙ = enum n` whenever
--   `enum n ∈ x` and `sₙ = Δ` otherwise. Every member of `x` is some `enum k` (surjectivity), so it is
--   caught by `s`; conversely each `sₙ ∈ x`, so anything above some `sₙ` is in `x`. (Classical: it
--   selects the sequence by deciding membership in `x`.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise123.lean#L226-L247
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise123.lean#L226-L247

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
variable (hsurj : ∀ {X : Set α}, V.mem X → ∃ n, enum n = X)
include hsurj
omit [DecidablePred V.mem]

theorem Scott1980.Neighborhood.Exercise123.filters_sequence_determined (x : V.Element) :
    ∃ s : ℕ → Set α, (∀ n, V.mem (s n)) ∧ ∀ Z, x.mem Z ↔ (V.mem Z ∧ ∃ n, s n ⊆ Z) := by sorry
