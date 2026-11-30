-- Prove2me | Theorems.hex_05.hex_6a.Thm_Scott1980_Neighborhood_ExampleB_mem_iff_exists_sigmaBot
-- name    : Scott1980.Neighborhood.ExampleB.mem_iff_exists_sigmaBot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:37:25.62645+00:00
-- url     : https://prove2.me/theorems/056a3b01-3f9a-4535-8694-e649947998e7
-- title:
--   Example B: mem iff exists sigma Bot
-- statement:
--   **Factoid (Scott 1981, PRG-19).** "`x = ⋃ₙ σₙ⊥`": every `x ∈ |B|` is the union of the finite
--   elements `σ⊥` whose generating cone `σΣ*` lies in `x`. In membership form, a neighbourhood `Z`
--   belongs to `x` iff `Z` lies in some `σ⊥ = ↑(σΣ*)` with `σΣ* ∈ x`.
--
--   This is the concrete "an element is uniquely determined by its finite approximations" in `|B|`
--   (`Basic.eq_iUnion_principal` specialized to `B`, where every neighbourhood is a cone). The further
--   arrangement of the `σ` into a single increasing chain `σ₀ ⪯ σ₁ ⪯ …` requires choice/enumeration and
--   is left to Scott's prose.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/ExampleB.lean#L271-L278
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/ExampleB.lean#L271-L278

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Data.List.Infix
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood NeighborhoodSystem

theorem Scott1980.Neighborhood.ExampleB.mem_iff_exists_sigmaBot (x : B.Element) {Z : Set Str} :
    x.mem Z ↔ ∃ σ, x.mem (cone σ) ∧ (sigmaBot σ).mem Z := by sorry
