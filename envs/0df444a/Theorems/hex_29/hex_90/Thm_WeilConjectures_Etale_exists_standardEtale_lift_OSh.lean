-- Prove2me | Theorems.hex_29.hex_90.Thm_WeilConjectures_Etale_exists_standardEtale_lift_OSh
-- name    : WeilConjectures.Etale.exists_standardEtale_lift_OSh
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:26.721337+00:00
-- url     : https://prove2.me/theorems/299029a3-1ea7-5644-9efc-634083550eef
-- title:
--   Lifting points of a standard étale algebra to the strict henselization
-- statement:
--   Let $s:\operatorname{Spec}\Omega\to S$ be a geometric point, $\mathcal O^{sh}$ the strict henselization at $s$ (an $R$-algebra) and $P$ a standard étale $R$-algebra $(R[X]/(f))_g$. Every ring map $\beta:P\to\Omega$ compatible on $R$ with $R\to\mathcal O^{sh}\to\Omega$ lifts to an $R$-algebra map $\chi:P\to\mathcal O^{sh}$ with $\chi$ followed by $\mathcal O^{sh}\to\Omega$ equal to $\beta$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 153.11 (tag 08HQ), p. 416. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 33.2 (tag 03PS), the strict henselization as a colimit over étale neighbourhoods, p. 45. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ed.hex_a2.Def_WeilConjectures_Etale_StrictHenselization

set_option autoImplicit false
open WeilConjectures
open CategoryTheory AlgebraicGeometry Polynomial
open WeilConjectures.Etale
universe u

theorem WeilConjectures.Etale.exists_standardEtale_lift_OSh
    {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
    {R : Type u} [CommRing R] [Algebra R (OSh s)] (P : StandardEtalePair R)
    (β : P.Ring →+* Ω)
    (hβ : β.comp (algebraMap R P.Ring) = (shToΩ s).hom.comp (algebraMap R (OSh s))) :
    ∃ χ : P.Ring →ₐ[R] OSh s, ∀ x, shToΩ s (χ x) = β x := by sorry
