-- Prove2me | Theorems.hex_30.hex_f5.Thm_Scott1980_Neighborhood_Exercise123_greedyElement_isTotal
-- name    : Scott1980.Neighborhood.Exercise123.greedyElement_isTotal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:51:08.848907+00:00
-- url     : https://prove2.me/theorems/30f5c01a-f655-5a48-90f1-b875b577d34b
-- title:
--   Exercise123: greedy Element is Total
-- statement:
--   **Exercise 1.23 — `{Yₙ}` is a total element.** Maximality: if `z` extends the greedy element
--   and `W ∈ z`, write `W = enum k` (surjectivity). For `k = 0`, `W = Y₀` is already in the greedy
--   element. For `k = m+1`: either the greedy step *accepted* `enum k` (then `W = Y_k` is in the
--   element), or it *rejected* it — but then `acc m ∩ enum k ∉ 𝒟`, contradicting that both `acc m`
--   (in the greedy element, hence in `z`) and `W` lie in the filter `z`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise123.lean#L201-L218
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise123.lean#L201-L218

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

theorem Scott1980.Neighborhood.Exercise123.greedyElement_isTotal : V.IsTotal (greedyElement V enum henum) := by sorry
