-- Prove2me | Theorems.hex_43.hex_ae.Thm_WeilConjectures_Etale_pullback_genHomOf
-- name    : WeilConjectures.Etale.pullback_genHomOf
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:51:53.980342+00:00
-- url     : https://prove2.me/theorems/43ae452d-19d3-531d-a8fb-34b2d1f149b5
-- title:
--   Pullback of the generator sheaves of étale schemes
-- statement:
--   Let $u:X'\to X$ be a morphism, $N\in\mathbb N$ and $m:A\to B$ a morphism of étale $X$-schemes; write $(\mathbb Z/N)_A$ for the generator sheaf of $A$ (extension by zero of the constant sheaf $\mathbb Z/N$). Then there are isomorphisms $u^*(\mathbb Z/N)_A\cong(\mathbb Z/N)_{A\times_XX'}$ and $u^*(\mathbb Z/N)_B\cong(\mathbb Z/N)_{B\times_XX'}$ under which $u^*$ of the map induced by $m$ corresponds to the map induced by $m\times_XX'$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Lemma 8.2 (3): compatibility of $f_!$ with base change, p. 82 (PDF p. 98). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d2.hex_09.Def_WeilConjectures_PoincareDuality_RelDualityGen

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale WeilConjectures.Etale.TorsionColim WeilConjectures.PoincareDuality

theorem WeilConjectures.Etale.pullback_genHomOf {X X' : Scheme.{0}} (u : X' ⟶ X) (N : ℕ) {A B : X.Etale} (m : A ⟶ B) :
    ∃ (eA : (smallEtalePullback u).obj (genSheaf A N) ≅
        genSheaf ((smallEtaleBaseChange u).obj A) N)
      (eB : (smallEtalePullback u).obj (genSheaf B N) ≅
        genSheaf ((smallEtaleBaseChange u).obj B) N),
      (smallEtalePullback u).map (genHomOf N m) ≫ eB.hom =
        eA.hom ≫ genHomOf N ((smallEtaleBaseChange u).map m) := by sorry
