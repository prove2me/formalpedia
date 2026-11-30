-- Prove2me | Theorems.hex_04.hex_a2.Thm_FoundationsML_MultiClass_crammer_singer_hinge_bounds_empirical_error
-- name    : FoundationsML.MultiClass.crammer_singer_hinge_bounds_empirical_error
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:07:45.374206+00:00
-- url     : https://prove2.me/theorems/04a2a204-73f6-5478-a55a-e1cc84c2d85e
-- title:
--   Crammer–Singer multiclass hinge: $[\![H_M(x)\ne y]\!]\le\max_r\{M_r\cdot x+1-\delta_{y,r}\}-M_y\cdot x$, Eq. (2), and zero loss iff Eq. (4)
-- statement:
--   This theorem collects the basic facts about the piecewise-linear surrogate loss introduced by Crammer and Singer (JMLR 2001, Section 3). That loss underlies their multiclass support vector machine.
--
--   **Setting.**
--
--   - A multiclass linear machine is a matrix $M\in\mathbb R^{k\times n}$ with rows $M_1,\dots,M_k$. The confidence of label $r$ on $x\in\mathbb R^n$ is $M_r\cdot x$.
--   - $H_M(x)$ is any label maximizing the confidence, with ties broken arbitrarily.
--   - $S=((x_1,y_1),\dots,(x_m,y_m))$ is a sample, and $\delta_{p,q}$ is $1$ if $p=q$ and $0$ otherwise.
--
--   The loss of example $i$ is
--   $$
--   \ell_i(M)=\max_r\{M_r\cdot x_i+1-\delta_{y_i,r}\}-M_{y_i}\cdot x_i .
--   $$
--
--   **Statement.**
--
--   1. $\ell_i(M)\ge0$ for every $i$.
--   2. $[\![H_M(x_i)\ne y_i]\!]\le\ell_i(M)$ for every $i$.
--   3. Eq. (2): the empirical error is bounded by the average loss,
--   $$
--   \epsilon_S(M)=\frac1m\sum_{i=1}^m[\![H_M(x_i)\ne y_i]\!]\le\frac1m\sum_{i=1}^m\ell_i(M).
--   $$
--   4. The equivalence of Eq. (3) and Eq. (4): $\ell_i(M)=0$ for all $i$ if and only if
--   $$
--   M_{y_i}\cdot x_i+\delta_{y_i,r}-M_r\cdot x_i\ge1\qquad\text{for all }i\text{ and all }r .
--   $$
--
--   The last item turns linear separability by a multiclass machine into the linear constraints of the Crammer–Singer quadratic program.
--
--   **Formalization Note.** Confidences are $\sum_jM_{r,j}v_j$. The predictor is any function $H$ satisfying $M_r\cdot v\le M_{H(v)}\cdot v$ for all $v$ and $r$. The maximum over labels is `Finset.sup'`, which is nonempty because it contains $y_i$.
-- source:
--   Crammer, Singer, On the Algorithmic Implementation of Multiclass Kernel-based Vector Machines, JMLR 2 (2001) 265-292 (https://www.jmlr.org/papers/volume2/crammer01a/crammer01a.pdf), Section 3, pp. 267-268: the piecewise linear bound replacing [[H_M(x) != y]], Eq. (1) empirical error, Eq. (2) its upper bound, and the equivalence of Eq. (3) (zero loss) with the constraints Eq. (4)

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem crammer_singer_hinge_bounds_empirical_error {n k m : ℕ} (M : Fin k → Fin n → ℝ) (x : Fin m → Fin n → ℝ) (y : Fin m → Fin k)
    (H : (Fin n → ℝ) → Fin k)
    (hH : ∀ v r, ∑ j, M r j * v j ≤ ∑ j, M (H v) j * v j) :
    let score : Fin k → (Fin n → ℝ) → ℝ := fun r v => ∑ j, M r j * v j
    let loss : Fin m → ℝ := fun i =>
      (univ.sup' ⟨y i, mem_univ _⟩ fun r => score r (x i) + 1 - (if y i = r then 1 else 0)) -
        score (y i) (x i)
    (∀ i, 0 ≤ loss i) ∧
    (∀ i, (if H (x i) ≠ y i then (1 : ℝ) else 0) ≤ loss i) ∧
    ((1 / (m : ℝ)) * ∑ i, (if H (x i) ≠ y i then (1 : ℝ) else 0) ≤ (1 / (m : ℝ)) * ∑ i, loss i) ∧
    ((∀ i, loss i = 0) ↔
      ∀ i r, score (y i) (x i) + (if y i = r then 1 else 0) - score r (x i) ≥ 1) := by sorry

end FoundationsML.MultiClass
