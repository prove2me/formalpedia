-- Prove2me | Theorems.hex_05.hex_27.Thm_EqTransfers_lemma_5_8
-- name    : EqTransfers.lemma_5_8
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:59:38.726342+00:00
-- url     : https://prove2.me/theorems/0527d140-2257-5c2f-ab25-5a28c39d172a
-- title:
--   Lemma 5.8 — three-point inequality for the Euclidean projection
-- statement:
--   Let $X\subseteq\mathbb R^n$ be nonempty, closed and convex, $x^{(0)},x^{(2)}\in X$, $u\in\mathbb R^n$, $\lambda>0$, and $x^{(1)}=\mathrm{Proj}_X(x^{(0)}+\lambda u)$. Then
--   $$\lambda\langle u,x^{(2)}-x^{(1)}\rangle\le\tfrac12\Big(\|x^{(2)}-x^{(0)}\|^2-\|x^{(2)}-x^{(1)}\|^2-\|x^{(1)}-x^{(0)}\|^2\Big).$$
--
--   Differences from the source:
--   - encoding: ℝ^n, x^(1) = Proj_X(x^(0) + λu) → EuclideanSpace ℝ (Fin n); x1 ∈ X minimizing ‖x − (x0 + λu)‖ over X; reason: the projection is this unique minimizer
-- source:
--   Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers, arXiv:2606.20960v1, Lemma 5.8, p. 14

import Mathlib

namespace EqTransfers

open Finset

/-- **Lemma 5.8** (Three-point Inequality) (Liu, Farina and Ozdaglar, Equilibrium with Internal
Transfers, arXiv:2606.20960v1, Lemma 5.8, p. 14). Let `X ⊆ ℝ^n` be a nonempty closed convex set.
For any `x⁽⁰⁾, x⁽²⁾ ∈ X`, any `u ∈ ℝ^n` and any `λ > 0`, define `x⁽¹⁾ = Proj_X(x⁽⁰⁾ + λu)`. Then
`λ⟨u, x⁽²⁾ − x⁽¹⁾⟩ ≤ ½(‖x⁽²⁾ − x⁽⁰⁾‖² − ‖x⁽²⁾ − x⁽¹⁾‖² − ‖x⁽¹⁾ − x⁽⁰⁾‖²)`.

**Formalization Note.** `ℝ^n` is `EuclideanSpace ℝ (Fin n)`. `x⁽¹⁾ = Proj_X(x⁽⁰⁾ + λu)` is
encoded as: `x⁽¹⁾ ∈ X` minimizes `‖x − (x⁽⁰⁾ + λu)‖` over `X` (the projection is this unique
minimizer). -/
theorem lemma_5_8 {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) (hne : X.Nonempty)
    (hcl : IsClosed X) (hcv : Convex ℝ X) (x0 x2 u : EuclideanSpace ℝ (Fin n))
    (hx0 : x0 ∈ X) (hx2 : x2 ∈ X) (lam : ℝ) (hlam : 0 < lam)
    (x1 : EuclideanSpace ℝ (Fin n)) (hx1 : x1 ∈ X)
    (hproj : ∀ y ∈ X, ‖x1 - (x0 + lam • u)‖ ≤ ‖y - (x0 + lam • u)‖) :
    lam * inner ℝ u (x2 - x1) ≤
      1 / 2 * (‖x2 - x0‖ ^ 2 - ‖x2 - x1‖ ^ 2 - ‖x1 - x0‖ ^ 2) := by sorry

end EqTransfers
