-- Prove2me | Theorems.hex_33.hex_31.Thm_WeilConjectures_Etale_eq_of_pullback_rationalPoints
-- name    : WeilConjectures.Etale.eq_of_pullback_rationalPoints
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:48.131711+00:00
-- url     : https://prove2.me/theorems/33317cf0-f990-5e3f-ba60-a8d381e0d498
-- title:
--   Maps of étale sheaves are determined by their pullbacks to rational points
-- statement:
--   Let $K$ be algebraically closed and $S$ locally of finite type over $K$. Two maps $f,g:F\to G$ of abelian étale sheaves on $S$ are equal if $x^*f=x^*g$ for every $K$-point $x$ of $S$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 b), p. 359; Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), I 2.12, p. 27; Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), 59.29.10 (tag 03PU), p. 38. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

theorem WeilConjectures.Etale.eq_of_pullback_rationalPoints {K : Type} [Field K] [IsAlgClosed K] {S : Scheme.{0}}
    (π : S ⟶ Spec (.of K)) [LocallyOfFiniteType π] {F G : SmallEtaleAbelianSheaf S} (f g : F ⟶ G)
    (h : ∀ x : Spec (.of K) ⟶ S, x ≫ π = 𝟙 _ →
      (smallEtalePullback x).map f = (smallEtalePullback x).map g) :
    f = g := by sorry
