-- Prove2me | Theorems.hex_2c.hex_51.Thm_IDPDilation_claim_16_1
-- name    : IDPDilation.claim_16_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:45:35.580903+00:00
-- url     : https://prove2.me/theorems/2c51b36b-8db9-5d3c-be16-af0412f93c1d
-- title:
--   Closing the gap between two grid right-hand sides by a bounded step (Ligthart, Claim 16.1)
-- statement:
--   Let $A\in\mathbb Z^{m\times n}$, whose first $d$ rows are singled out, and let $G\in\mathbb Z_{\ge0}$ bound the $\ell_\infty$-Graver complexity of the augmented matrix
--
--   $$A'=\begin{bmatrix}A&\begin{matrix}I_d\\O\end{matrix}\end{bmatrix},$$
--
--   in the sense that every integer kernel vector of $A'$ is a conformal sum of kernel vectors with entries bounded by $G$. Put $B=(2G+1)^dG$. Let $M\ge1$, $r'\in\mathbb Z^m$, $x_A,x_B\in\mathbb Z^n$, $z\in\mathbb Z^d$ and $j^*\in[d]$ satisfy
--
--   $$Ax_A=r',\qquad Ax_B=r'+M\begin{bmatrix}z\\0\end{bmatrix},\qquad |z_{j^*}|>B .$$
--
--   Then there are $\hat x_A,\hat x_B\in\mathbb Z^n$ and a step $p\in\mathbb Z^d$ with $p\sqsubseteq z$ (each $p_j$ lies between $0$ and $z_j$), $0<|p_{j^*}|<|z_{j^*}|$, such that
--
--   $$A\hat x_A=r'+M\begin{bmatrix}p\\0\end{bmatrix},\qquad A\hat x_B=r'+M\begin{bmatrix}z-p\\0\end{bmatrix},\qquad [\hat x_A,\hat x_B]\prec_r[x_A,x_B].$$
--
--   In words: two solutions on the grid $r'+M(\mathbb Z^d\times\{0\})$ whose grid offsets differ a lot can be replaced by two solutions with strictly closer offsets, without increasing any separable convex objective. Iterating this proves Lemma 16, which bounds the offsets needed in the periodic convexity arguments for Lemma 17 and Theorem 1.
--
--   **Formalization Note** For two vectors, row-wise majorization $[\hat x_A,\hat x_B]\prec_r[x_A,x_B]$ means that $\hat x_A+\hat x_B=x_A+x_B$ and every coordinate of $\hat x_A$ and $\hat x_B$ lies between the corresponding coordinates of $x_A$ and $x_B$; this is how it is stated here. The source uses $B=|F|\cdot G$ with $|F|=(2G+1)^d$.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Section 2.3, pp. 14–15, Claim 16.1 in the proof of Lemma 16 (B = |F|·G with F = {g ∈ Z^d : ‖g‖∞ ≤ G}). Cited as [Lig26] in the mission source; Lemma 16 feeds Lemma 17 and Theorem 1.

import Mathlib

open Matrix

namespace IDPDilation

theorem claim_16_1 {ρ' τ : Type} [Fintype τ] {d : ℕ} (A : Matrix (Fin d ⊕ ρ') τ ℤ)
    (G : ℕ)
    (hG : ∀ y : τ ⊕ Fin d → ℤ,
      Matrix.fromCols A (Matrix.fromRows (1 : Matrix (Fin d) (Fin d) ℤ) (0 : Matrix ρ' (Fin d) ℤ))
        *ᵥ y = 0 →
      ∃ gs : List (τ ⊕ Fin d → ℤ),
        (∀ g ∈ gs, Matrix.fromCols A
            (Matrix.fromRows (1 : Matrix (Fin d) (Fin d) ℤ) (0 : Matrix ρ' (Fin d) ℤ)) *ᵥ g = 0 ∧
          (∀ j, 0 ≤ g j * y j ∧ |g j| ≤ |y j|) ∧ ∀ j, |g j| ≤ (G : ℤ)) ∧ gs.sum = y)
    (M : ℕ) (hM : 1 ≤ M) (r' : Fin d ⊕ ρ' → ℤ) (xA xB : τ → ℤ) (z : Fin d → ℤ)
    (hA : A *ᵥ xA = r') (hB : A *ᵥ xB = r' + (M : ℤ) • Sum.elim z 0)
    (j0 : Fin d) (hz : (((2 * G + 1) ^ d * G : ℕ) : ℤ) < |z j0|) :
    ∃ (xA' xB' : τ → ℤ) (p : Fin d → ℤ),
      (∀ j, (0 ≤ p j ∧ p j ≤ z j) ∨ (z j ≤ p j ∧ p j ≤ 0)) ∧ 0 < |p j0| ∧ |p j0| < |z j0| ∧
      A *ᵥ xA' = r' + (M : ℤ) • Sum.elim p 0 ∧ A *ᵥ xB' = r' + (M : ℤ) • Sum.elim (z - p) 0 ∧
      xA' + xB' = xA + xB ∧
      ∀ t, (min (xA t) (xB t) ≤ xA' t ∧ xA' t ≤ max (xA t) (xB t)) ∧
        (min (xA t) (xB t) ≤ xB' t ∧ xB' t ≤ max (xA t) (xB t)) := by sorry

end IDPDilation
