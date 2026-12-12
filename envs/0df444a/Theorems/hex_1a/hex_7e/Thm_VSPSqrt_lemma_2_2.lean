-- Prove2me | Theorems.hex_1a.hex_7e.Thm_VSPSqrt_lemma_2_2
-- name    : VSPSqrt.lemma_2_2
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T19:38:42.851897+00:00
-- url     : https://prove2.me/theorems/1a7e19b1-491c-503a-ae55-2d8a146aafad
-- title:
--   Lemma 2.2 — lift identity
-- statement:
--   Let $k\ge1$. For $y\in\mathbb R^n$ and $G$ symmetric, with $Z\sim\gamma_n$ and $G'\sim\mathrm{GOE}(n)$ independent and $w=y+iZ$:
--
--   1. **Lift identity.** $F_k(y,G)=\mathbb E_{Z,G'}\bigl[(w^T(G+iG')w)^k\bigr]$.
--   2. **Reality.** $F_k(y,G)$ is real.
--   3. **Degree $2k$ in $y$.** For each $G$, $y\mapsto F_k(y,G)$ is a polynomial of degree at most $2k$. It is orthogonal in $L^2(\gamma_n)$ to every real polynomial of degree below $2k$.
--   4. **Degree $k$ in $G$.** For each $y$, $G\mapsto F_k(y,G)$ is a polynomial in the entries of $G$ of degree at most $k$. It is orthogonal in $L^2(\mathrm{GOE}(n))$ to every real polynomial in the entries of degree below $k$.
--   5. **Mean zero.** $\mathbb E\,F_k(Y,G)=0$ under $\gamma_n\otimes\mathrm{GOE}(n)$.
--
--   Items 3–4 are the meaning of "a pure chaos of degrees $(2k,k)$". The lift identity is the bridge between the Hermite definition of $F_k$ and the quadratic form $Q=\frac12w^T(G+iG')w$ analysed in Section 4.
-- source:
--   C. Wang, "Tight Bounds on the Randomized Communication Complexity of Vector-in-Subspace", arXiv:2610.30052 (2026), https://arxiv.org/abs/2610.30052, Section 2.4, Lemma 2.2, p. 6

import Mathlib
import Definitions.hex_46.hex_06.Def_VSPSqrt_Component

open MeasureTheory ProbabilityTheory Complex

namespace VSPSqrt
theorem lemma_2_2 (n k : ℕ) (hk : 1 ≤ k) :
    (∀ (y : Vec n) (G : Mat n), Fk k n y G =
      ∫ q, bilin (cMat G q.2) (cplx y q.1) (cplx y q.1) ^ k ∂((gaussVec n).prod (goe n))) ∧
    (∀ (y : Vec n) (G : Mat n), (Fk k n y G).im = 0) ∧
    (∀ G : Mat n, ∃ P : MvPolynomial (Fin n) ℂ, P.totalDegree ≤ 2 * k ∧
      ∀ y : Vec n, Fk k n y G = MvPolynomial.eval (fun i => (y i : ℂ)) P) ∧
    (∀ (G : Mat n) (p : MvPolynomial (Fin n) ℝ), p.totalDegree < 2 * k →
      ∫ y, Fk k n y G * (MvPolynomial.eval (fun i => y i) p : ℂ) ∂(gaussVec n) = 0) ∧
    (∀ y : Vec n, ∃ P : MvPolynomial (Fin n × Fin n) ℂ, P.totalDegree ≤ k ∧
      ∀ G : Mat n, Fk k n y G = MvPolynomial.eval (fun ij => (G ij.1 ij.2 : ℂ)) P) ∧
    (∀ (y : Vec n) (p : MvPolynomial (Fin n × Fin n) ℝ), p.totalDegree < k →
      ∫ G, Fk k n y G * (MvPolynomial.eval (fun ij => G ij.1 ij.2) p : ℂ) ∂(goe n) = 0) ∧
    ∫ p, Fk k n p.1 p.2 ∂(gaussPair n) = 0 := by sorry
end VSPSqrt
