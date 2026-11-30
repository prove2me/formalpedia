-- Prove2me | Theorems.hex_35.hex_a8.Thm_IDPDilation_lemma_17_jensen
-- name    : IDPDilation.lemma_17_jensen
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:39:46.743065+00:00
-- url     : https://prove2.me/theorems/35a80f08-f411-5b48-b425-13c1d5b7dcd2
-- title:
--   Periodic discrete Jensen inequality for separable convex IP value functions (Ligthart, Lemma 17, uniform-weight case)
-- statement:
--   Let $\mathcal A$ be a class of integer matrices that is closed under inverting columns and has the IDP after an $N$-dilation, $N\ge1$. Let $A\in\mathcal A$ have $d+m'$ rows and $n$ columns, and write right-hand sides as $[z;0]$ with $z\in\mathbb Z^d$ in the first $d$ coordinates. Assume the augmented matrix
--
--   $$A'=\begin{bmatrix}A & \begin{matrix}I_d\\ O\end{matrix}\end{bmatrix}$$
--
--   has Graver complexity $g_\infty(A')\le G$: every integer kernel element of $A'$ is a sum of conformal kernel elements with entries at most $G$ in absolute value. Let $B=(2G+1)^dG$ and choose $\ell$ with $(2dB+1)^d\le 2^\ell$; put $M=2^\ell N=O(G)^{d(d+1)}N$. Let $f(x)=\sum_jg_j(x_j)$ be separable convex with convex $g_j:\mathbb R\to\mathbb R$, and let $r\in\mathbb Z^{d+m'}$.
--
--   Suppose $k\ge1$, and that $x_1,\dots,x_k\in\mathbb Z^n$ and $z_1,\dots,z_k\in\mathbb Z^d$ satisfy
--
--   $$Ax_i=r+M\,[z_i;0]\quad(i\in[k]),\qquad z_1+\dots+z_k=0 .$$
--
--   Then for every $\varepsilon>0$ there is $\hat x\in\mathbb Z^n$ with $A\hat x=r$ and
--
--   $$k\,f(\hat x)\le\sum_{i=1}^kf(x_i)+\varepsilon .$$
--
--   In terms of the value function $h(z)=\inf\{f(x):Ax=r+M[z;0],\ x\in\mathbb Z^n\}$, this says
--
--   $$h(0)\le\frac1k\sum_{i=1}^kh(z_i)$$
--
--   whenever $z_1+\dots+z_k=0$, with no bound on the $z_i$. This is inequality (10) in Ligthart's proof of Lemma 17 with uniform weights, the finite-objective case. By translation and the rational-LP reduction of the paper, it yields the convex extensibility of $h$, i.e. the periodic convexity of separable convex integer programming value functions.
--
--   **Formalization Note** The row index set $\mathrm{Fin}(d+m')$ is identified with $\mathrm{Fin}\,d\oplus\mathrm{Fin}\,m'$ via `finSumFinEquiv`. The Graver hypothesis is stated for this reindexed $A'$, as `Matrix.fromCols A (Matrix.fromRows 1 0)`. The objective is real-valued; this is the source's finite function $\tilde f$.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, p. 15 Lemma 17 and pp. 15-19 its proof: inequality (10) h(0) <= (1/k) Σ h(z̃_i) for z̃_1+...+z̃_k = 0 in the finite case, via Lemma 16 (bounded grid shift, B = O(G)^{d+1}), Claim 17.1 (M = 2^ℓ N with 2^ℓ >= W = (2dB+1)^d) and the existence of x*.

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

namespace IDPDilation

open FourBlockIP.FPT Matrix

theorem lemma_17_jensen (cls : MatrixClass) (N : ℕ) (hN : 0 < N) (hIDP : IDPAfterDilation cls N)
    (hcls : ClosedUnderInvertingColumns cls) {d m' n : ℕ} (A : Matrix (Fin (d + m')) (Fin n) ℤ)
    (hA : (⟨d + m', n, A⟩ : SizedMatrix) ∈ cls) (G : ℕ)
    (hG : ∀ y : Fin n ⊕ Fin d → ℤ,
      Matrix.fromCols (A.submatrix finSumFinEquiv id)
          (Matrix.fromRows (1 : Matrix (Fin d) (Fin d) ℤ) (0 : Matrix (Fin m') (Fin d) ℤ)) *ᵥ y = 0 →
      ∃ gs : List (Fin n ⊕ Fin d → ℤ),
        (∀ g ∈ gs, Matrix.fromCols (A.submatrix finSumFinEquiv id)
            (Matrix.fromRows (1 : Matrix (Fin d) (Fin d) ℤ) (0 : Matrix (Fin m') (Fin d) ℤ)) *ᵥ g = 0 ∧
          (∀ j, 0 ≤ g j * y j ∧ |g j| ≤ |y j|) ∧ ∀ j, |g j| ≤ (G : ℤ)) ∧ gs.sum = y)
    (ℓ : ℕ) (hℓ : (2 * d * ((2 * G + 1) ^ d * G) + 1) ^ d ≤ 2 ^ ℓ) (r : Fin (d + m') → ℤ)
    (k : ℕ) (hk : 0 < k) (x : Fin k → Fin n → ℤ) (z : Fin k → Fin d → ℤ) (hz : ∑ i, z i = 0)
    (hx : ∀ i, (fun a => ∑ j, A a j * x i j) =
      r + ((2 ^ ℓ * N : ℕ) : ℤ) • (fun a => Sum.elim (z i) (0 : Fin m' → ℤ) (finSumFinEquiv.symm a)))
    (g : Fin n → ℝ → ℝ) (hg : ∀ j, ConvexOn ℝ Set.univ (g j)) (ε : ℝ) (hε : 0 < ε) :
    ∃ xh : Fin n → ℤ, (fun a => ∑ j, A a j * xh j) = r ∧
      (k : ℝ) * ∑ j, g j (xh j) ≤ ∑ i, ∑ j, g j (x i j) + ε := by sorry

end IDPDilation
