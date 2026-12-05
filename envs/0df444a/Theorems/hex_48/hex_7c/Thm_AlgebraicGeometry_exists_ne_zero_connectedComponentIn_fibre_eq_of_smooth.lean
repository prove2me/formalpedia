-- Prove2me | Theorems.hex_48.hex_7c.Thm_AlgebraicGeometry_exists_ne_zero_connectedComponentIn_fibre_eq_of_smooth
-- name    : AlgebraicGeometry.exists_ne_zero_connectedComponentIn_fibre_eq_of_smooth
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:03:34.000188+00:00
-- url     : https://prove2.me/theorems/487cbd64-cfad-5ae2-9e83-b8ec3d89bc1e
-- title:
--   $X^0$ is open and closed over a dense open of an integral affine base
-- statement:
--   For $f:X\to Y$ with a section $\sigma$ ($f\circ\sigma=\mathrm{id}$), $X^0$ denotes the set of points $x$ lying in the connected component of the fibre $f^{-1}(f(x))$ that contains $\sigma(f(x))$. Let $R$ be a noetherian domain, $f:X\to\operatorname{Spec}R$ smooth and quasi-compact with a section $\sigma$. There are $a\neq0$ in $R$, an open $O$ and a closed $C$ of $X$ such that over $D(a)$: $x\in X^0\iff x\in O\iff x\in C$.
-- source:
--   Stacks Project, chapter More on Morphisms (chapter PDF compiled 2026-07-14), Lemma 29.3 (tag 055N), p. 86. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.exists_ne_zero_connectedComponentIn_fibre_eq_of_smooth
    {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of R)) [Smooth f] [QuasiCompact f] (σ : Spec (.of R) ⟶ X) (hσ : σ ≫ f = 𝟙 _) :
    ∃ a : R, a ≠ 0 ∧ ∃ O : Set X, IsOpen O ∧ ∃ C : Set X, IsClosed C ∧
      ∀ x : X, a ∉ (f x).asIdeal →
        (x ∈ connectedComponentIn (f ⁻¹' {f x}) (σ (f x)) ↔ x ∈ O) ∧
          (x ∈ connectedComponentIn (f ⁻¹' {f x}) (σ (f x)) ↔ x ∈ C) := by sorry
