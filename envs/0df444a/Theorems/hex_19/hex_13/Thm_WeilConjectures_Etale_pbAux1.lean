-- Prove2me | Theorems.hex_19.hex_13.Thm_WeilConjectures_Etale_pbAux1
-- name    : WeilConjectures.Etale.pbAux1
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:58:04.63525+00:00
-- url     : https://prove2.me/theorems/1913d19e-5826-5ec2-96bf-73330c450967
-- title:
--   Pullback identity for iterated fibre products (first projection)
-- statement:
--   For $f:X\to Y$, $\pi:T\to X$ and $l:T\to X\times_Y T$ (fibre product of $f$ and $\pi\circ f$), composing $l$ with the canonical isomorphism to $(X\times_YX)\times_XT$ and the first projections gives the first projection of $l$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u

theorem WeilConjectures.Etale.pbAux1 {X Y T : Scheme.{u}} (f : X ⟶ Y) (π : T ⟶ X) (l : T ⟶ pullback f (π ≫ f)) :
    l ≫ (pullbackLeftPullbackSndIso f f π).inv ≫ pullback.fst (pullback.snd f f) π ≫
      pullback.fst f f = l ≫ pullback.fst f (π ≫ f) := by sorry
