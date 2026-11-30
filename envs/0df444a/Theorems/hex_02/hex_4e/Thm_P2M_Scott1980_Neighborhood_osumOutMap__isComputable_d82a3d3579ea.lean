-- Prove2me | Theorems.hex_02.hex_4e.Thm_P2M_Scott1980_Neighborhood_osumOutMap__isComputable_d82a3d3579ea
-- name    : P2M_Scott1980_Neighborhood_osumOutMap__isComputable_d82a3d3579ea
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:22:12.546394+00:00
-- url     : https://prove2.me/theorems/024e8c31-830c-573c-a20d-dbc85714118c
-- title:
--   P2 M Scott1980 Neighborhood osum Out Map  is Computable d82a3d3579ea: P2 M Scott1980 Neighborhood osum Out Map  is Computable d82a3d3579ea
-- statement:
--   **`out₁` is computable.** Symmetric to `out₀` via `rightPart`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise715.lean#L1291-L1320
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise715.lean#L1291-L1320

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

theorem P2M_Scott1980_Neighborhood_osumOutMap__isComputable_d82a3d3579ea :
    IsComputableMapS (osumPresentation h₀ h₁ (P₀ := P₀) (P₁ := P₁)) P₁.toScott osumOutMap₁ := by sorry

alias «Scott1980».«Neighborhood».«osumOutMap₁_isComputable» := P2M_Scott1980_Neighborhood_osumOutMap__isComputable_d82a3d3579ea
