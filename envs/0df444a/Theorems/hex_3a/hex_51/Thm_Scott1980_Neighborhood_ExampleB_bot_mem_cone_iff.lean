-- Prove2me | Theorems.hex_3a.hex_51.Thm_Scott1980_Neighborhood_ExampleB_bot_mem_cone_iff
-- name    : Scott1980.Neighborhood.ExampleB.bot_mem_cone_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:05:26.687054+00:00
-- url     : https://prove2.me/theorems/3a513a13-5f40-570e-8a33-09991842257c
-- title:
--   Example B: bot mem cone iff
-- statement:
--   **`⊥` sits only in the cone of the empty prefix.** `⊥.mem(σΣ*) ↔ σ = Λ`: `⊥`'s only
--   neighbourhood is `Δ = ΛΣ*` (`cone_nil`), and a cone determines its prefix (`cone_injective`).
--   (Used by Exercise 2.17's base case, where `g(1)=⊥` is stated only at the input `⊥`.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/ExampleB.lean#L184-L188
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/ExampleB.lean#L184-L188

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Data.List.Infix
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood NeighborhoodSystem

theorem Scott1980.Neighborhood.ExampleB.bot_mem_cone_iff {σ : Str} : B.bot.mem (cone σ) ↔ σ = [] := by sorry
