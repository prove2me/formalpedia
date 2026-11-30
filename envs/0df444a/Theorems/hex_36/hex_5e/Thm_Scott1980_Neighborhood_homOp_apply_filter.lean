-- Prove2me | Theorems.hex_36.hex_5e.Thm_Scott1980_Neighborhood_homOp_apply_filter
-- name    : Scott1980.Neighborhood.homOp_apply_filter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:22:19.108134+00:00
-- url     : https://prove2.me/theorems/365e44b6-8917-5961-b36b-dd5653140166
-- title:
--   Neighborhood: hom Op apply filter
-- statement:
--   **Action lemma.** `homOp` realizes the composite `g ↦ k ∘ g ∘ j` on filters of strict maps:
--   `homOp(ĝ) = (k ∘ g ∘ j)^`. Proved by reducing to single step neighbourhoods through the strict
--   representation.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem69.lean#L162-L204
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem69.lean#L162-L204

import Definitions.hex_38.hex_aa.Def_Scott1980_Neighborhood_Definition68
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise510
universe u
variable {α β γ : Type*}
  {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
variable (T : Endofunctor DomainObj) (D E : DomainObj)
  (j : ApproximableMap D.sys (T.obj D).sys)
  (k : ApproximableMap (T.obj E).sys E.sys)
  (hj : IsStrict j) (hk : IsStrict k)

theorem Scott1980.Neighborhood.homOp_apply_filter (g : StrictMap (T.obj D).sys (T.obj E).sys) :
    (homOp T D E j k hj hk).toElementMap (toStrictFilter g)
      = toStrictFilter (homOpComp T D E j k hj hk g) := by sorry
