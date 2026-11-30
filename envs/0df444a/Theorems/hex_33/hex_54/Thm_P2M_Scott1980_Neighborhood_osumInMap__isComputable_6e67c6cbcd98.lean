-- Prove2me | Theorems.hex_33.hex_54.Thm_P2M_Scott1980_Neighborhood_osumInMap__isComputable_6e67c6cbcd98
-- name    : P2M_Scott1980_Neighborhood_osumInMap__isComputable_6e67c6cbcd98
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:22:29.013196+00:00
-- url     : https://prove2.me/theorems/335485c1-1933-45e8-b2a3-d27da0f916e8
-- title:
--   P2 M Scott1980 Neighborhood osum In Map  is Computable 6e67c6cbcd98: P2 M Scott1980 Neighborhood osum In Map  is Computable 6e67c6cbcd98
-- statement:
--   **`in₁` is computable.** Symmetric to `in₀`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise715.lean#L1222-L1254
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise715.lean#L1222-L1254

import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
import Definitions.hex_2a.hex_84.Def_Scott1980_Neighborhood_Exercise715
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*}
open Exercise510
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  (h₀ : ∀ X, V₀.mem X → X.Nonempty) (h₁ : ∀ Y, V₁.mem Y → Y.Nonempty)
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
variable {P₀ P₁}
variable {h₀ h₁}
variable (P₀ P₁)

theorem P2M_Scott1980_Neighborhood_osumInMap__isComputable_6e67c6cbcd98 :
    IsComputableMapS P₁.toScott (osumPresentation h₀ h₁ (P₀ := P₀) (P₁ := P₁)) osumInMap₁ := by sorry

alias «Scott1980».«Neighborhood».«osumInMap₁_isComputable» := P2M_Scott1980_Neighborhood_osumInMap__isComputable_6e67c6cbcd98
