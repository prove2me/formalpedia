-- Prove2me | Theorems.hex_2e.hex_b1.Thm_Scott1980_Neighborhood_Theorem52_subst_value
-- name    : Scott1980.Neighborhood.Theorem52.subst_value
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:47:55.223129+00:00
-- url     : https://prove2.me/theorems/2eb1e7f2-0bd7-5da9-a3d1-feaf0d7a69d7
-- title:
--   Theorem52: subst value
-- statement:
--   **Theorem 5.2, base value law (Scott 1981, PRG-19).** `(λx.τ)(σ) = τ[σ/x]` evaluated: applying
--   the abstraction `curry g` (in free-variable context `v`) to `x` substitutes, giving `g(v, x)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem52.lean#L47-L49
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem52.lean#L47-L49

import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_10.hex_09.Def_Scott1980_Neighborhood_Theorem52
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ δ : Type*}
  {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
  {V₃ : NeighborhoodSystem δ}
open Scott1980.Neighborhood.Theorem52

theorem Scott1980.Neighborhood.Theorem52.subst_value (g : ApproximableMap (prod V₀ V₁) V₂) (v : V₀.Element) (x : V₁.Element) :
    (toApproxMap ((curry g).toElementMap v)).toElementMap x = g.toElementMap (pair v x) := by sorry
