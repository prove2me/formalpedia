-- Prove2me | Theorems.hex_01.hex_8c.Thm_Yamashita2026_prop_main_inf
-- name    : Yamashita2026.prop_main_inf
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T10:36:03.296488+00:00
-- url     : https://prove2.me/theorems/018c9cf5-38f8-5519-8163-3fc1f5c6447e
-- title:
--   Proposition 1 at p = infinity: V(A)V(B) >= lambda_1 lambda_2 ||[A,B]||_inf^2
-- statement:
--   For every state rho and Hermitian A, B, V_rho(A) V_rho(B) >= lambda_1(rho) lambda_2(rho) ||[A,B]||_inf^2.
-- source:
--   H. Yamashita, K. Koshihara, A. Mayumi and G. Kimura, Separating State Dependence from Noncommutativity in Quantum Uncertainty Relations, arXiv:2611.38371 (2026), Proposition 1, p = infinity

import Definitions.hex_00.hex_43.Def_Yamashita2026_Defs
import Mathlib

namespace Yamashita2026

open Matrix
open scoped ComplexOrder

theorem prop_main_inf {d : ℕ} (ρ A B : Mat d) (hρ : IsState ρ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    lam ρ 0 * lam ρ 1 * schattenInf (comm A B) ^ 2 ≤ variance ρ A * variance ρ B := by
  sorry

end Yamashita2026
