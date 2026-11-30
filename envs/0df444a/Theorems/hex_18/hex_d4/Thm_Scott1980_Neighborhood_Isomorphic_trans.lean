-- Prove2me | Theorems.hex_18.hex_d4.Thm_Scott1980_Neighborhood_Isomorphic_trans
-- name    : Scott1980.Neighborhood.Isomorphic.trans
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:10:41.301241+00:00
-- url     : https://prove2.me/theorems/18d48dd6-9510-5d2c-be06-8a3a9557257d
-- title:
--   Isomorphic: trans
-- statement:
--   `≅ᴰ` is transitive (`OrderIso.trans`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Basic.lean#L481-L483
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Basic.lean#L481-L483

import Mathlib.Data.Set.Basic
import Mathlib.Order.Hom.Basic
import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood

theorem Scott1980.Neighborhood.Isomorphic.trans {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
    {V₂ : NeighborhoodSystem γ} (h₀ : V₀ ≅ᴰ V₁) (h₁ : V₁ ≅ᴰ V₂) : V₀ ≅ᴰ V₂ := by sorry
