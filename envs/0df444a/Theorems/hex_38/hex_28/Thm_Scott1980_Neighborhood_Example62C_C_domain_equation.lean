-- Prove2me | Theorems.hex_38.hex_28.Thm_Scott1980_Neighborhood_Example62C_C_domain_equation
-- name    : Scott1980.Neighborhood.Example62C.C_domain_equation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:02:26.819389+00:00
-- url     : https://prove2.me/theorems/3828c81c-4d17-5931-8e5b-dd466e9884a5
-- title:
--   Example62 C: C domain equation
-- statement:
--   **Example 6.2 (Scott 1981, PRG-19) — the domain equation `C ≅ {{Λ}} + C + C`.** Scott's domain
--   `C` of finite-or-infinite binary sequences is, as a domain, isomorphic to the three-way separated sum
--   `𝟙 + C + C`: a sequence is bottom, the finished empty sequence `Λ` (the `𝟙` summand), or begins with
--   `0` or `1` (the two `C` summands).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example62C.lean#L683-L685
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example62C.lean#L683-L685

import Definitions.hex_ea.hex_3f.Def_Scott1980_Neighborhood_Example62
import Definitions.hex_75.hex_80.Def_Scott1980_Neighborhood_Example44
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_e4.hex_36.Def_Scott1980_Neighborhood_Example62C
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ExampleB Example44 Example62
variable {α β γ : Type*}
variable (V₀ : NeighborhoodSystem α) (V₁ : NeighborhoodSystem β) (V₂ : NeighborhoodSystem γ)
variable {V₀ V₁ V₂}
open Scott1980.Neighborhood.Example62C

theorem Scott1980.Neighborhood.Example62C.C_domain_equation :
    C ≅ᴰ sum3 unitSys C C unitSys_nonempty C_nonempty C_nonempty := by sorry
