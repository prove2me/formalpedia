-- Prove2me | Theorems.hex_16.hex_3c.Thm_TransducerLCU_reuseExtrapolationError
-- name    : TransducerLCU.reuseExtrapolationError
-- status  : Proved
-- author  : @Yuxin
-- created : 2026-12-12T20:04:40.553527+00:00
-- url     : https://prove2.me/theorems/163c81ad-2678-533f-a2a6-db20f8f30337
-- title:
--   Error and coefficient weight of high-order finite reuse
-- statement:
--   Let $S$ be a transducer of $V$ with private block $T$ and catalyst map $\Gamma$. Assume $I-T$ is invertible, $\|T\|\le1$, and $N\ge4\|(I-T)^{-1}\|$. For each of the $N^q$ equally weighted tuples of $q$ shifts in $\{0,\ldots,N-1\}$, let $k$ be its coordinate sum and take the signed window $(M+k)P_{M+k}/M-kP_k/M$ of length-$n$ reuse blocks $P_n$. For positive $M,N$, their average differs from $V$ by at most $(2\|\Gamma\|^2/M)2^{-q}$ in operator norm. The sum of the absolute coefficient weights before grouping repeated lengths is at most $1+2q(N-1)/M$.
-- source:
--   Geometric averaging and signed windows in https://arxiv.org/abs/2609.40073v1, Theorem 3.5.

import Mathlib
import Definitions.hex_e8.hex_a0.Def_TransducerLCU_FiniteReuse
import Theorems.hex_f2.hex_ba.Thm_TransducerLCU_lemma_2_7
import Theorems.hex_71.hex_67.Thm_TransducerLCU_reuseShiftedWindow
import Theorems.hex_13.hex_ea.Thm_TransducerLCU_reuseGeometricDecay

open Matrix TransducerLCU
open scoped Matrix.Norms.L2Operator

theorem TransducerLCU.reuseExtrapolationError {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (V : Matrix ι ι ℂ) (Γ : Matrix κ ι ℂ)
    (hS : IsTransducer S V Γ) (hInv : IsUnit (1 - tBlock S)) (hT : ‖tBlock S‖ ≤ 1)
    (M N q : ℕ) (hM : 0 < M) (hN : 0 < N) (hScale : 4 * resolventNorm S ≤ N) :
    let k (j : Fin q → Fin N) : ℕ := ∑ i, (j i).val
    let b : ℝ := ((N : ℝ) ^ q)⁻¹
    let X : Matrix ι ι ℂ := ∑ j : Fin q → Fin N, (b : ℂ) •
      ((((M + k j : ℕ) : ℂ) / (M : ℂ)) • reuseP S (M + k j) -
       ((k j : ℂ) / (M : ℂ)) • reuseP S (k j))
    ‖V - X‖ ≤ (2 * wComplexity Γ / M) * (1 / 2 : ℝ) ^ q ∧
      (∑ j : Fin q → Fin N, b * (((M + k j : ℕ) : ℝ) / M + (k j : ℝ) / M)) ≤
        1 + 2 * ((q * (N - 1) : ℕ) : ℝ) / M := by sorry
