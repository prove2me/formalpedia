-- Prove2me | Theorems.hex_2c.hex_20.Thm_Scott1980_Neighborhood_Xenum_codePair
-- name    : Scott1980.Neighborhood.Xenum_codePair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:10:06.321476+00:00
-- url     : https://prove2.me/theorems/2c208a79-797a-5f78-84fd-000313e3b766
-- title:
--   Neighborhood: Xenum code Pair
-- statement:
--   `Xenum (codePair a b) = [X_a, X_b]` (a one-entry, always-consistent function-space
--   neighbourhood); a thin wrapper around `Xenum_singleton`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem76.lean#L144-L148
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem76.lean#L144-L148

import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_fe.hex_e8.Def_Scott1980_Neighborhood_Theorem76
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
variable (P : ComputablePresentation V)

theorem Scott1980.Neighborhood.Xenum_codePair (gN : ℕ → ℕ)
    (hgN : ∀ c, gN c = 1 ↔ (stepFun (funListOf P P (decodeList c))
      : Set (ApproximableMap V V)).Nonempty) (a b : ℕ) :
    Xenum P P gN (codePair a b) = step (P.X a) (P.X b) := by sorry
