-- Prove2me | Theorems.hex_3e.hex_18.Thm_Yamashita2026_thm_main_inf
-- name    : Yamashita2026.thm_main_inf
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T10:32:14.601589+00:00
-- url     : https://prove2.me/theorems/3e180600-f856-5d08-b07e-9d7454449171
-- title:
--   Theorem 2 at p = infinity: V(A)V(B) >= |<[A,B]>|^2/4 + Cov(A,B)^2 + lambda_1 lambda_2 ||[A,B]||_inf^2
-- statement:
--   For every density matrix rho and Hermitian A, B, V_rho(A) V_rho(B) >= (1/4)|<[A,B]>_rho|^2 + Cov_rho(A,B)^2 + lambda_1(rho) lambda_2(rho) ||[A,B]||_inf^2 (operator norm).
-- source:
--   H. Yamashita, K. Koshihara, A. Mayumi and G. Kimura, Separating State Dependence from Noncommutativity in Quantum Uncertainty Relations, arXiv:2611.38371 (2026), Theorem 2, eq. (MainResult), p = infinity

import Definitions.hex_00.hex_43.Def_Yamashita2026_Defs
import Mathlib

namespace Yamashita2026

open Matrix
open scoped ComplexOrder

theorem thm_main_inf {d : ℕ} (ρ A B : Mat d) (hρ : IsState ρ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    ‖expect ρ (comm A B)‖ ^ 2 / 4 + covariance ρ A B ^ 2
      + lam ρ 0 * lam ρ 1 * schattenInf (comm A B) ^ 2
      ≤ variance ρ A * variance ρ B := by
  sorry

end Yamashita2026
