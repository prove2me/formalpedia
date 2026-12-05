-- Prove2me | Theorems.hex_3e.hex_dc.Thm_WeilConjectures_Etale_pbAux2
-- name    : WeilConjectures.Etale.pbAux2
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:58:05.415095+00:00
-- url     : https://prove2.me/theorems/3edc1f0c-a3c4-538e-aef8-80f4c883bffc
-- title:
--   Pullback identity for iterated fibre products (second projection)
-- statement:
--   In the same situation, composing $l$ with the canonical isomorphism, the first projection and the second projection of $X\times_YX$ gives the second projection of $l$ followed by $\pi$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u

theorem WeilConjectures.Etale.pbAux2 {X Y T : Scheme.{u}} (f : X ⟶ Y) (π : T ⟶ X) (l : T ⟶ pullback f (π ≫ f)) :
    l ≫ (pullbackLeftPullbackSndIso f f π).inv ≫ pullback.fst (pullback.snd f f) π ≫
      pullback.snd f f = l ≫ pullback.snd f (π ≫ f) ≫ π := by sorry
