-- Prove2me | Theorems.hex_0e.hex_d8.Thm_IDPDilation_bounded_grid_shift
-- name    : IDPDilation.bounded_grid_shift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:16:54.910367+00:00
-- url     : https://prove2.me/theorems/0ed80e01-4c0f-5cd2-ac98-17398d351104
-- title:
--   Moving grid right-hand sides into a bounded box (Ligthart, Lemma 16)
-- statement:
--   Let $A\in\mathbb Z^{m\times n}$ have rows split into a first block of $d$ rows and the remaining rows. Consider the augmented matrix
--
--   $$A'=\begin{pmatrix}A & \begin{matrix}I_d\\ O\end{matrix}\end{pmatrix}\in\mathbb Z^{m\times(n+d)},$$
--
--   whose extra columns are the unit vectors of the first $d$ rows. Assume that $A'$ has $\ell_\infty$-Graver complexity at most $G$. That is, every integral kernel element of $A'$ is a sum of integral kernel elements that are conformal to it and have sup-norm at most $G$.
--
--   Let $M\ge0$, $r\in\mathbb Z^m$, and let $x_1,\dots,x_k\in\mathbb Z^n$ and $z_1,\dots,z_k\in\mathbb Z^d$ satisfy
--
--   $$z_1+\dots+z_k=0,\qquad Ax_i=r+M\begin{pmatrix}z_i\\0\end{pmatrix}\quad(i=1,\dots,k).$$
--
--   Put $B=(2G+1)^d\,G$, the number of integer points in the sup-norm ball of radius $G$ in $\mathbb Z^d$, times $G$. Then there exist $\hat x_1,\dots,\hat x_k\in\mathbb Z^n$ and $\hat z_1,\dots,\hat z_k\in\mathbb Z^d$ with the following properties.
--
--   1. $A\hat x_i=r+M\begin{pmatrix}\hat z_i\\0\end{pmatrix}$ for all $i$, and $\hat z_1+\dots+\hat z_k=0$.
--   2. $\|\hat z_i\|_\infty\le B$ for all $i$.
--   3. $\hat x_1+\dots+\hat x_k=x_1+\dots+x_k$.
--   4. Every coordinatewise bound $\ell\le x_{i,t}\le u$ that holds for all $i$ also holds for all $\hat x_{i,t}$.
--
--   Thus solutions on the grid $r+M(\mathbb Z^d\times\{0\})$ whose grid offsets sum to zero can be re-balanced so that all offsets lie in a box whose size depends only on $G$ and $d$, not on $M$ or $k$. This is the step that reduces periodic convexity of value functions to a bounded number of grid points.
--
--   **Formalization Note** The augmented matrix is `Matrix.fromCols A (Matrix.fromRows 1 0)` with rows indexed by `Fin d ⊕ ρ'`. The vector $\begin{pmatrix}z\\0\end{pmatrix}$ is `Sum.elim z 0`. Properties 3 and 4 are the parts of Ligthart's refinement relation $\prec_r$ that are retained.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Lemma 16 and Claim 16.1, p. 14-15 (bound B = |F|·G with F the sup-norm ball of radius G in Z^d).

import Mathlib

open Matrix

namespace IDPDilation

theorem bounded_grid_shift {ρ' τ : Type} [Fintype τ] {d : ℕ} (A : Matrix (Fin d ⊕ ρ') τ ℤ)
    (G : ℕ)
    (hG : ∀ y : τ ⊕ Fin d → ℤ,
      Matrix.fromCols A (Matrix.fromRows (1 : Matrix (Fin d) (Fin d) ℤ) (0 : Matrix ρ' (Fin d) ℤ))
        *ᵥ y = 0 →
      ∃ gs : List (τ ⊕ Fin d → ℤ),
        (∀ g ∈ gs, Matrix.fromCols A
            (Matrix.fromRows (1 : Matrix (Fin d) (Fin d) ℤ) (0 : Matrix ρ' (Fin d) ℤ)) *ᵥ g = 0 ∧
          (∀ j, 0 ≤ g j * y j ∧ |g j| ≤ |y j|) ∧ ∀ j, |g j| ≤ (G : ℤ)) ∧ gs.sum = y)
    (M : ℕ) (r : Fin d ⊕ ρ' → ℤ) (k : ℕ) (xs : Fin k → τ → ℤ) (zs : Fin k → Fin d → ℤ)
    (hz : ∑ i, zs i = 0) (hA : ∀ i, A *ᵥ xs i = r + (M : ℤ) • Sum.elim (zs i) 0) :
    ∃ (xs' : Fin k → τ → ℤ) (zs' : Fin k → Fin d → ℤ),
      (∀ i, A *ᵥ xs' i = r + (M : ℤ) • Sum.elim (zs' i) 0) ∧
      ∑ i, zs' i = 0 ∧ (∀ i j, |zs' i j| ≤ (((2 * G + 1) ^ d * G : ℕ) : ℤ)) ∧
      ∑ i, xs' i = ∑ i, xs i ∧
      (∀ t (lo hi : ℤ), (∀ i, lo ≤ xs i t ∧ xs i t ≤ hi) → ∀ i, lo ≤ xs' i t ∧ xs' i t ≤ hi) := by sorry

end IDPDilation
