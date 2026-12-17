-- Prove2me | Theorems.hex_46.hex_f2.Thm_Yamashita2026_thm_main
-- name    : Yamashita2026.thm_main
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T10:31:11.513487+00:00
-- url     : https://prove2.me/theorems/46f2d492-58f1-531a-9282-70f506778ea5
-- title:
--   Theorem 2: V(A)V(B) >= |<[A,B]>|^2/4 + Cov(A,B)^2 + lambda_1 lambda_2 / 4^(1/p) ||[A,B]||_p^2 for 1 <= p < infinity
-- statement:
--   For every density matrix rho on C^d, Hermitian A, B and real p >= 1, V_rho(A) V_rho(B) >= (1/4)|<[A,B]>_rho|^2 + Cov_rho(A,B)^2 + lambda_1(rho) lambda_2(rho) 4^(-1/p) ||[A,B]||_p^2, with lambda_1 <= lambda_2 the two smallest eigenvalues of rho.
-- source:
--   H. Yamashita, K. Koshihara, A. Mayumi and G. Kimura, Separating State Dependence from Noncommutativity in Quantum Uncertainty Relations, arXiv:2611.38371 (2026), Theorem 2, eq. (MainResult)

import Definitions.hex_00.hex_43.Def_Yamashita2026_Defs
import Mathlib

namespace Yamashita2026

open Matrix
open scoped ComplexOrder

theorem thm_main {d : ℕ} (ρ A B : Mat d) (hρ : IsState ρ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (p : ℝ) (hp : 1 ≤ p) :
    ‖expect ρ (comm A B)‖ ^ 2 / 4 + covariance ρ A B ^ 2
      + lam ρ 0 * lam ρ 1 / (4 : ℝ) ^ (1 / p) * schatten p (comm A B) ^ 2
      ≤ variance ρ A * variance ρ B := by
  sorry

end Yamashita2026
