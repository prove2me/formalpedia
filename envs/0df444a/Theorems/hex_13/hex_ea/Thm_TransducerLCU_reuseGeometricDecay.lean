-- Prove2me | Theorems.hex_13.hex_ea.Thm_TransducerLCU_reuseGeometricDecay
-- name    : TransducerLCU.reuseGeometricDecay
-- status  : Proved
-- author  : @Yuxin
-- created : 2026-12-12T19:40:34.1639+00:00
-- url     : https://prove2.me/theorems/13ea47b9-4d90-5b2d-a5ae-11f1d30c718b
-- title:
--   Resolvent estimate and geometric decay of the finite-reuse average
-- statement:
--   Let $T$ be a contraction on a finite-dimensional Hilbert space with $I-T$ invertible. For $N>0$, set $G_N(T)=N^{-1}\sum_{j=0}^{N-1}T^j$. Then $G_N(T)=N^{-1}(I-T)^{-1}(I-T^N)$, with $\|G_N(T)\|\le 2\|(I-T)^{-1}\|/N$. If $N\ge4\|(I-T)^{-1}\|$, the $q$-th power has norm at most $2^{-q}$ for every nonnegative integer $q$.
-- source:
--   https://arxiv.org/abs/2609.40073v1, Sec. 3.2, Eqs. (106) and (111)–(113).

import Mathlib
import Definitions.hex_e8.hex_a0.Def_TransducerLCU_FiniteReuse

open Matrix TransducerLCU
open scoped Matrix.Norms.L2Operator

theorem TransducerLCU.reuseGeometricDecay {κ : Type} [Fintype κ] [DecidableEq κ]
    (T : Matrix κ κ ℂ) (N : ℕ) (hN : 0 < N)
    (hT : ‖T‖ ≤ 1) (hInv : IsUnit (1 - T)) :
    reuseG T N = ((N : ℂ)⁻¹) • ((1 - T)⁻¹ * (1 - T ^ N)) ∧
    ‖reuseG T N‖ ≤ 2 * ‖(1 - T)⁻¹‖ / N ∧
    (4 * ‖(1 - T)⁻¹‖ ≤ N → ∀ q : ℕ, ‖(reuseG T N) ^ q‖ ≤ (1 / 2 : ℝ) ^ q) := by sorry
