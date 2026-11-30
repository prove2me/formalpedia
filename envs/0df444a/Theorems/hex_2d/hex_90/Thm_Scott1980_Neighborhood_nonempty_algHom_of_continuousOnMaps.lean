-- Prove2me | Theorems.hex_2d.hex_90.Thm_Scott1980_Neighborhood_nonempty_algHom_of_continuousOnMaps
-- name    : Scott1980.Neighborhood.nonempty_algHom_of_continuousOnMaps
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:27:53.422491+00:00
-- url     : https://prove2.me/theorems/2d903b0a-c1a6-51f8-b1b5-8c8be95f3a69
-- title:
--   Neighborhood: nonempty alg Hom of continuous On Maps
-- statement:
--   **Theorem 6.9 (Scott 1981, PRG-19).** If `T` is continuous on maps and `D ≅ T(D)` (so `D` is a
--   `T`-algebra via `i : T(D) → D`), then for any `T`-algebra `B = (E, k)` with `k` strict there is a
--   homomorphism `D → E`. The homomorphism is the least fixed point of `λh. k ∘ T(h) ∘ j`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem69.lean#L213-L252
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem69.lean#L213-L252

import Definitions.hex_38.hex_aa.Def_Scott1980_Neighborhood_Definition68
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise510
universe u
variable {α β γ : Type*}
  {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.nonempty_algHom_of_continuousOnMaps
    (T : Endofunctor DomainObj) (hT : ContinuousOnMaps T)
    {D : DomainObj} (iso : Iso (T.obj D) D)
    (B : TAlgebra T) (hk : IsStrict B.str) :
    Nonempty {g : AlgHom (⟨D, iso.hom⟩ : TAlgebra T) B // IsStrict g.hom} := by sorry
