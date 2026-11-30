-- Prove2me | Theorems.hex_39.hex_89.Thm_P2M_Scott1980_Neighborhood_smashProj__isComputable_54bfb5823e3d
-- name    : P2M_Scott1980_Neighborhood_smashProj__isComputable_54bfb5823e3d
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:21:39.74476+00:00
-- url     : https://prove2.me/theorems/39896938-10a1-5d1c-8323-2f42ceb03ab3
-- title:
--   P2 M Scott1980 Neighborhood smash Proj  is Computable 54bfb5823e3d: P2 M Scott1980 Neighborhood smash Proj  is Computable 54bfb5823e3d
-- statement:
--   **The smash projection `p₁` is computable.** Symmetric to `smashProj₀_isComputable`, using the
--   effective right factor `Sum.inr ⁻¹' (smashEnum n) = X¹_{effR n}`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise715.lean#L665-L699
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise715.lean#L665-L699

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
  (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
variable {P₀ P₁}
variable (P₀ P₁)

theorem P2M_Scott1980_Neighborhood_smashProj__isComputable_54bfb5823e3d :
    IsComputableMapS (smashPresentation P₀ P₁) P₁.toScott (smashProj₁ V₀ V₁) := by sorry

alias «Scott1980».«Neighborhood».«smashProj₁_isComputable» := P2M_Scott1980_Neighborhood_smashProj__isComputable_54bfb5823e3d
