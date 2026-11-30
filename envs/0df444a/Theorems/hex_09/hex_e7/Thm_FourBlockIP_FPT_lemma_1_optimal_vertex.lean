-- Prove2me | Theorems.hex_09.hex_e7.Thm_FourBlockIP_FPT_lemma_1_optimal_vertex
-- name    : FourBlockIP.FPT.lemma_1_optimal_vertex
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:57:05.261704+00:00
-- url     : https://prove2.me/theorems/09e7dd2f-6c42-5357-8c53-f8a0b690fd29
-- title:
--   Lemma 1 of KLL: an optimal convex representation with affinely independent support
-- statement:
--   Let $z_i\in\mathbb R^m$ ($i\in I$, $I$ finite), let $\varphi_i\in\mathbb R$, and let $y\in\operatorname{conv}\{z_i\}$, i.e. the linear program
--
--   $$\min\Big\{\sum_i\lambda_i\varphi_i\ :\ \lambda\ge0,\ \sum_i\lambda_i=1,\ \sum_i\lambda_iz_i=y\Big\}\tag{$*$}$$
--
--   is feasible. Then $(*)$ has an optimal solution $\lambda$ whose support points $\{z_i:\lambda_i\neq0\}$ are affinely independent.
--
--   In the proof of Lemma 1 of Koutecký–Lassota–Ligthart, $\varphi_i=f(kz_i)$ and $(*)$ is the best upper bound $\sum_i\lambda_if(kz_i)$ in inequality (3). Restricting to an optimal $\lambda$ with affinely independent support is what makes an interpolating affine function $h$ exist. It also makes $P=\operatorname{conv}\{z_i:\lambda_i\ne0\}$ a simplex of dimension at most $d$, to which Lemma 3 is applied.
--
--   **Formalization Note** Points are in `Fin m → ℝ` and indexed by a finite type; the support is the subtype `{i // λ i ≠ 0}`; optimality is stated against every feasible $\lambda'$.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block IP is in FPT, pp. 5-6, proof of Lemma 1: 'For the sake of showing (3), we may assume that λ minimizes the right-hand side of (3) under the constraints (4). In particular, we may assume that it is a vertex solution of the corresponding linear program, of which the nonzero basic coordinates have corresponding constraint matrix columns (z_i, 1) that are linearly independent. This allows us to assume that all z_i in (3) are affinely independent.' Constraints (4): Σ λ_i = 1, Σ λ_i z_i = z, λ ≥ 0.

import Mathlib

namespace FourBlockIP.FPT

theorem lemma_1_optimal_vertex {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (z : ι → Fin m → ℝ) (φ : ι → ℝ) (y : Fin m → ℝ)
    (hy : ∃ lam : ι → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ ∑ i, lam i • z i = y) :
    ∃ lam : ι → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ ∑ i, lam i • z i = y ∧
      AffineIndependent ℝ (fun i : {i // lam i ≠ 0} => z i) ∧
      ∀ lam' : ι → ℝ, (∀ i, 0 ≤ lam' i) → ∑ i, lam' i = 1 → ∑ i, lam' i • z i = y →
        ∑ i, lam i * φ i ≤ ∑ i, lam' i * φ i := by sorry

end FourBlockIP.FPT
