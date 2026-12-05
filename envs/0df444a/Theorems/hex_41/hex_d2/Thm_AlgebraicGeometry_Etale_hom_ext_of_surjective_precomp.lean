-- Prove2me | Theorems.hex_41.hex_d2.Thm_AlgebraicGeometry_Etale_hom_ext_of_surjective_precomp
-- name    : AlgebraicGeometry.Etale.hom_ext_of_surjective_precomp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:03:14.228508+00:00
-- url     : https://prove2.me/theorems/41d2d28a-ef5e-5c27-a682-5d0ff759e719
-- title:
--   Morphisms into an étale scheme agreeing after a surjection are equal
-- statement:
--   Let $i:T_0\to T$ be surjective, $f:X\to S$ étale, $g:T\to S$, and $a,b:T\to X$ with $f\circ a=f\circ b=g$. If $a\circ i=b\circ i$, then $a=b$.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 36.13 (tag 02GE): the diagonal of an unramified morphism is an open immersion, p. 76. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits

theorem AlgebraicGeometry.Etale.hom_ext_of_surjective_precomp
    {T0 T X S : AlgebraicGeometry.Scheme.{u}} (i : T0 ⟶ T)
    [AlgebraicGeometry.Surjective i]
    (f : X ⟶ S) [AlgebraicGeometry.Etale f] (g : T ⟶ S)
    (a b : T ⟶ X) (ha : a ≫ f = g) (hb : b ≫ f = g)
    (heq : i ≫ a = i ≫ b) : a = b := by sorry
