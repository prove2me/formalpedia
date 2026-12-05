-- Prove2me | Theorems.hex_02.hex_55.Thm_AlgebraicGeometry_units_quotient_pow_finite_of_isIntegral
-- name    : AlgebraicGeometry.units_quotient_pow_finite_of_isIntegral
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:07.549724+00:00
-- url     : https://prove2.me/theorems/02555df9-03e6-5534-9f1e-b349b52c5dc8
-- title:
--   $\mathcal O(X)^\times/(\mathcal O(X)^\times)^n$ is finite
-- statement:
--   Let $k$ be algebraically closed, $X$ an integral scheme locally of finite type over $k$ and $n>0$. Then the quotient of $\Gamma(X,\mathcal O_X)^\times$ by its subgroup of $n$-th powers is finite.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 69.1 (tag 03RQ), proof (the $n$-th power map on $k^*$ is surjective), p. 111. Stacks Project, chapter Varieties (chapter PDF compiled 2026-07-14), Lemma 28.2 (tag 04L5) and its proof, p. 52. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open AlgebraicGeometry
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.units_quotient_pow_finite_of_isIntegral
    (k : Type u) [hk : Field k] [hkclosed : IsAlgClosed k]
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [hXint : IsIntegral X] [hf : LocallyOfFiniteType f]
    (n : ℕ) (hn : 0 < n) :
    Finite (Γ(X, ⊤)ˣ ⧸ (powMonoidHom (α := Γ(X, ⊤)ˣ) n).range) := by sorry
