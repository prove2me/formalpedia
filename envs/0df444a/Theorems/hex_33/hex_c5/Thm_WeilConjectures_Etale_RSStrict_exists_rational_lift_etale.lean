-- Prove2me | Theorems.hex_33.hex_c5.Thm_WeilConjectures_Etale_RSStrict_exists_rational_lift_etale
-- name    : WeilConjectures.Etale.RSStrict.exists_rational_lift_etale
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T17:59:43.426237+00:00
-- url     : https://prove2.me/theorems/33c585ca-17e1-586f-8806-49f5991d2437
-- title:
--   Rational points lift along étale morphisms over an algebraically closed field
-- statement:
--   Let $K$ be algebraically closed, $a:\operatorname{Spec}K\to Y$, $j:U\to Y$ étale and $y\in U$ with $j(y)$ the image of $a$. There is $b:\operatorname{Spec}K\to U$ with $j\circ b=a$ and image $y$.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 36.11 (tag 02G7), p. 75–76. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed

open WeilConjectures WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale

theorem WeilConjectures.Etale.RSStrict.exists_rational_lift_etale {K : Type} [Field K] [IsAlgClosed K] {Y U : Scheme.{0}}
    (a : Spec (.of K) ⟶ Y) (j : U ⟶ Y) [Etale j] (y : U) (hy : j y = a default) :
    ∃ b : Spec (.of K) ⟶ U, b ≫ j = a ∧ b default = y := by sorry
