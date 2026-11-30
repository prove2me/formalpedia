-- Prove2me | Theorems.hex_1b.hex_64.Thm_FourBlockIP_Cor8_proximity_bound_tightening
-- name    : FourBlockIP.Cor8.proximity_bound_tightening
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:09:30.753191+00:00
-- url     : https://prove2.me/theorems/1b64ae08-489e-5f03-b56f-c727a0743285
-- title:
--   LP–IP proximity bound for bound tightening (proof of Corollary 8)
-- statement:
--   This is the proximity step in the proof of Corollary 8 for 4-block integer programs with all blocks bounded by $\Delta$. It is stated for an arbitrary constraint matrix with bounded entries, which applies in particular to the 4-block matrix with $N=p+tn$ columns.
--
--   Let $A\in\mathbb Z^{m\times N}$ have entries $|A_{ij}|\le\Delta$. Let $b\in\mathbb Z^m$, let $l,u\in\mathbb Z^N$ be variable bounds and let $c\in\mathbb Q^N$ be a linear objective. Suppose $y^*\in\mathbb Q^N$ is an optimal solution of the linear programming relaxation
--   $$\min\{c^\top y : Ay=b,\ l\le y\le u,\ y\in\mathbb Q^N\},$$
--   and suppose the integer program has a feasible point. Then there is an optimal solution $x^*$ of the integer program
--   $$\min\{c^\top x : Ax=b,\ l\le x\le u,\ x\in\mathbb Z^N\}$$
--   such that, with $\Delta_1=\max(\Delta,1)$,
--   $$\|x^*-y^*\|_\infty\le N\,\bigl(\sqrt N\,\Delta_1\bigr)^N .$$
--
--   Consequently the variable bounds may be tightened to $l'_j=\max\{l_j,\lceil y^*_j-B\rceil\}$ and $u'_j=\min\{u_j,\lfloor y^*_j+B\rfloor\}$ with $B=N(\sqrt N\Delta_1)^N$ without losing $x^*$. Then $\log\|u'-l'\|_\infty\le\log(1+2B)$ is polynomial in $N$ and $\log\Delta_1$, which yields the running time of Corollary 8 when Theorem 2 is applied to the tightened instance.
--
--   **Formalization Note** The source allows infinite bounds $l_j=-\infty$, $u_j=+\infty$ and a real objective $c$. Here the bounds are finite integers and $c$, $y^*$ are rational, matching the rational LP setting of the platform's proximity theorem. The source bounds the maximum subdeterminant by Hadamard as $(\sqrt{N}\Delta)^N$; here $\Delta$ is replaced by $\max(\Delta,1)$ so that the identity rows encoding the bounds are covered when $\Delta=0$.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block Integer Programming is in FPT (mission source), proof of Corollary 8 (p. 15): proximity bound from [CGST86, Theorem 1] (cf. [HKW14, Theorem 3.14]) with B = (p+tn)·max subdeterminant, and the Hadamard bound B ≤ (p+tn)(√(p+tn)·Δ)^(p+tn).

import Mathlib

open Matrix

namespace FourBlockIP.Cor8

theorem proximity_bound_tightening {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℤ) (Δ : ℕ)
    (hA : ∀ i j, |A i j| ≤ (Δ : ℤ)) (b : Fin m → ℤ) (l u : Fin N → ℤ) (c : Fin N → ℚ)
    (y : Fin N → ℚ)
    (hy : (∀ i, ∑ j, (A i j : ℚ) * y j = b i) ∧ ∀ j, (l j : ℚ) ≤ y j ∧ y j ≤ u j)
    (hyopt : ∀ y' : Fin N → ℚ, (∀ i, ∑ j, (A i j : ℚ) * y' j = b i) →
      (∀ j, (l j : ℚ) ≤ y' j ∧ y' j ≤ u j) → ∑ j, c j * y j ≤ ∑ j, c j * y' j)
    (hfeas : ∃ x : Fin N → ℤ, (∀ i, ∑ j, A i j * x j = b i) ∧ ∀ j, l j ≤ x j ∧ x j ≤ u j) :
    ∃ x : Fin N → ℤ, (∀ i, ∑ j, A i j * x j = b i) ∧ (∀ j, l j ≤ x j ∧ x j ≤ u j) ∧
      (∀ x' : Fin N → ℤ, (∀ i, ∑ j, A i j * x' j = b i) → (∀ j, l j ≤ x' j ∧ x' j ≤ u j) →
        ∑ j, c j * (x j : ℚ) ≤ ∑ j, c j * (x' j : ℚ)) ∧
      ∀ j, |(x j : ℝ) - (y j : ℝ)| ≤ (N : ℝ) * (Real.sqrt N * (max Δ 1 : ℕ)) ^ N := by sorry

end FourBlockIP.Cor8
