-- Prove2me | Theorems.hex_11.hex_ac.Thm_WeilConjectures_PoincareDuality_FundSucc_exists_curveFibration_etale
-- name    : WeilConjectures.PoincareDuality.FundSucc.exists_curveFibration_etale
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:48.127943+00:00
-- url     : https://prove2.me/theorems/11ac2a0d-8fe9-52c3-8b4b-6d87349f2e7c
-- title:
--   Smooth schemes are locally étale over an affine line
-- statement:
--   Let $V$ be smooth of relative dimension $d+1$ over a field $K$ and $v\in V$. There are an affine open $W\ni v$, a $K$-algebra $B$ of finite type smooth of dimension $d$ and an étale map $W\to\mathbb A^1_B$ compatible with the maps to $\operatorname{Spec}K$.
-- source:
--   Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, proof of Lemma 1.14, p. 149 (PDF p. 165): locally, every morphism of type S of relative dimension > 1 factors as X → S → Spec k with d(X/S) = 1. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory AlgebraicGeometry

theorem WeilConjectures.PoincareDuality.FundSucc.exists_curveFibration_etale {K : Type} [Field K] {V : Scheme.{0}} (f : V ⟶ Spec (.of K))
    (d : ℕ) [SmoothOfRelativeDimension (d + 1) f] (v : V) :
    ∃ (W : Scheme.{0}) (h : W ⟶ V) (_ : IsOpenImmersion h) (B : Type) (_ : CommRing B)
      (_ : Algebra K B) (_ : Algebra.FiniteType K B) (u : W ⟶ Spec (.of (Polynomial B)))
      (q : Spec (.of B) ⟶ Spec (.of K)),
      Etale u ∧ IsAffine W ∧ v ∈ Set.range h ∧ SmoothOfRelativeDimension d q ∧
        u ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* Polynomial B)) ≫ q = h ≫ f := by sorry
