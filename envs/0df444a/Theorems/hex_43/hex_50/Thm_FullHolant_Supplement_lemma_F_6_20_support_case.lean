-- Prove2me | Theorems.hex_43.hex_50.Thm_FullHolant_Supplement_lemma_F_6_20_support_case
-- name    : FullHolant.Supplement.lemma_F_6_20_support_case
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:59:31.576696+00:00
-- url     : https://prove2.me/theorems/435009db-f68e-5c51-9017-866d0f043369
-- title:
--   Lemma F.6.20 (support alternative) — if three matching cosets cover each other and two differ, their matchings differ on exactly four variables
-- statement:
--   This is the support-level part of the second alternative of Lemma F.6.20 (Three matching products on a line).
--
--   Let $\sigma_0,\sigma_1,\sigma_2$ be perfect matchings of the variable set $[m]$, written as fixed-point-free involutions. For each $k$ let
--   $$S_k=\{y\in\{0,1\}^m:\ y_u\oplus y_{\sigma_k(u)}=x^{(k)}_u\oplus x^{(k)}_{\sigma_k(u)}\ \text{for all }u\}$$
--   be the matching coset through a point $x^{(k)}$; it is the support of a tensor product of nonsingular diagonal or anti-diagonal binaries on the edges of $\sigma_k$. Assume:
--   1. no point belongs to just one support, that is, every $y\in S_k$ lies in some $S_l$ with $l\ne k$;
--   2. the supports $S_0$ and $S_1$ are different.
--
--   Then $\sigma_0$ and $\sigma_1$ differ on exactly four variables:
--   $$\#\{u\in[m]:\ \sigma_0(u)\ne\sigma_1(u)\}=4.$$
--
--   Hypothesis 1 holds whenever three matching products satisfy a linear relation with all coefficients nonzero. Under hypothesis 2 the supports do not all coincide, and the paper's argument runs as follows. Each $S_k$ is the union of its intersections with the other two supports. Two proper affine subspaces cover an affine space only when they are disjoint parallel hyperplanes, so $S_0\cap S_1$ is a hyperplane of $S_0$. Its dimension equals the number $b$ of components of the union of $\sigma_0$ and $\sigma_1$ ([lemma_F_6_20_component_dimension](p2m:theorem/f3dd024b-01bf-5ee7-af92-5ea67ae837b3)), so $b=k-1$ with $k=m/2$. By [lemma_F_6_20_four_cycle](p2m:theorem/7c87f634-02f4-563f-ab21-6891b120008c), exactly one component is a four-cycle and all other edges coincide.
--
--   **Formalization Note.** The matchings are a family `σ : Fin 3 → Fin m → Fin m`, and the coset of $\sigma_k$ is described through its offsets at the reference point `x k`. Hypothesis 2 is stated as the failure of $y\in S_0\Leftrightarrow y\in S_1$ for all $y$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Lemma F.6.20 and its proof, second case ('Otherwise each S_i is the union of its intersections with the other two supports. Two proper affine subspaces cover an affine space only when they are disjoint parallel hyperplanes ... Here b = k - 1, so exactly one component is a four-cycle and all other edges coincide.'), p.F-44 (PDF p.62).

import Mathlib

set_option autoImplicit false

open Finset

namespace FullHolant.Supplement

theorem lemma_F_6_20_support_case {m : ℕ} (σ : Fin 3 → Fin m → Fin m) (hσ : ∀ k u, σ k (σ k u) = u)
    (hσf : ∀ k u, σ k u ≠ u) (x : Fin 3 → Fin m → Bool)
    (hcov : ∀ (k : Fin 3) (y : Fin m → Bool),
      (∀ u, (y u ^^ y (σ k u)) = (x k u ^^ x k (σ k u))) →
      ∃ l, l ≠ k ∧ ∀ u, (y u ^^ y (σ l u)) = (x l u ^^ x l (σ l u)))
    (hne : ¬ ∀ y : Fin m → Bool, (∀ u, (y u ^^ y (σ 0 u)) = (x 0 u ^^ x 0 (σ 0 u))) ↔
      (∀ u, (y u ^^ y (σ 1 u)) = (x 1 u ^^ x 1 (σ 1 u)))) :
    (univ.filter (fun u => σ 0 u ≠ σ 1 u)).card = 4 := by sorry

end FullHolant.Supplement
