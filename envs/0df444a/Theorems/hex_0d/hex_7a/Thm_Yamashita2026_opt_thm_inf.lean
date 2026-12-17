-- Prove2me | Theorems.hex_0d.hex_7a.Thm_Yamashita2026_opt_thm_inf
-- name    : Yamashita2026.opt_thm_inf
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T10:34:21.679843+00:00
-- url     : https://prove2.me/theorems/0d7ac9e9-2026-5c3b-9783-a97956bdf8d5
-- title:
--   Theorem 2, optimality at p = infinity: lambda_1 lambda_2 is the largest admissible coefficient
-- statement:
--   For d >= 2 and a state rho: if (1/4)|<[A,B]>|^2 + Cov(A,B)^2 + c ||[A,B]||_inf^2 <= V(A)V(B) for all Hermitian A, B, then c <= lambda_1(rho) lambda_2(rho).
-- source:
--   H. Yamashita, K. Koshihara, A. Mayumi and G. Kimura, Separating State Dependence from Noncommutativity in Quantum Uncertainty Relations, arXiv:2611.38371 (2026), Theorem 2 (optimality), p = infinity

import Definitions.hex_00.hex_43.Def_Yamashita2026_Defs
import Mathlib

namespace Yamashita2026

open Matrix
open scoped ComplexOrder

theorem opt_thm_inf {d : ℕ} (hd : 2 ≤ d) (ρ : Mat d) (hρ : IsState ρ) (c : ℝ)
    (hc : ∀ A B : Mat d, A.IsHermitian → B.IsHermitian →
      ‖expect ρ (comm A B)‖ ^ 2 / 4 + covariance ρ A B ^ 2 + c * schattenInf (comm A B) ^ 2
        ≤ variance ρ A * variance ρ B) :
    c ≤ lam ρ 0 * lam ρ 1 := by
  sorry

end Yamashita2026
