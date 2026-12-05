-- Prove2me | Theorems.hex_0b.hex_f3.Thm_AlgebraicGeometry_finite_etale_generic_restriction_bijective
-- name    : AlgebraicGeometry.finite_etale_generic_restriction_bijective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:03:35.644732+00:00
-- url     : https://prove2.me/theorems/0bf3965c-8b6f-5aab-b0ff-a357f1d47967
-- title:
--   Finite étale covers of a normal integral scheme are determined at the generic point
-- statement:
--   Let $X$ be an integral scheme whose local rings are integrally closed domains, and $A$, $B$ finite étale over $X$. Restriction to the generic point gives a bijection $\operatorname{Hom}_X(A,B)\to\operatorname{Hom}_{\eta}(A_\eta,B_\eta)$.
-- source:
--   Stacks Project, chapter Fundamental Groups of Schemes (chapter PDF compiled 2026-07-14), Lemma 10.7 (tag 0BQI) and Proposition 11.3 (tag 0BQM), p. 25–27. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open AlgebraicGeometry
set_option autoImplicit false
universe u
open CategoryTheory TopologicalSpace

theorem AlgebraicGeometry.finite_etale_generic_restriction_bijective
    (X : Scheme.{u}) [hX : IsIntegral X]
    (hnormal : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧
      IsIntegrallyClosed (X.presheaf.stalk x))
    (A B : Over X) [hAfin : IsFinite A.hom] [hAet : Etale A.hom]
    [hBfin : IsFinite B.hom] [hBet : Etale B.hom] :
    Function.Bijective
      (fun h : A ⟶ B =>
        (Over.pullback (X.fromSpecStalk (genericPoint X))).map h) := by sorry
