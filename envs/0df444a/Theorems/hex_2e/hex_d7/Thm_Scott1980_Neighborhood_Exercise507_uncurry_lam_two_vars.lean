-- Prove2me | Theorems.hex_2e.hex_d7.Thm_Scott1980_Neighborhood_Exercise507_uncurry_lam_two_vars
-- name    : Scott1980.Neighborhood.Exercise507.uncurry_lam_two_vars
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:25:08.075209+00:00
-- url     : https://prove2.me/theorems/2ed72bec-6fc5-53b9-b35f-89d7058c9f1d
-- title:
--   Exercise507: uncurry lam two vars
-- statement:
--   The two encodings are mutually inverse: uncurrying the two-variable abstraction returns the
--   original two-variable function.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise507.lean#L87-L88
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise507.lean#L87-L88

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_97.hex_18.Def_Scott1980_Neighborhood_Exercise507
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise507
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α β γ δ : Type*}
  {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  {V₂ : NeighborhoodSystem γ} {V₃ : NeighborhoodSystem δ}

theorem Scott1980.Neighborhood.Exercise507.uncurry_lam_two_vars (g : ApproximableMap (prod V₀ V₁) V₂) : uncurry (curry g) = g := by sorry
