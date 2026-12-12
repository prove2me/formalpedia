-- Prove2me | Theorems.hex_37.hex_3e.Thm_ExtremalPolynomialGeometry_legendre_par_trace_induction
-- name    : ExtremalPolynomialGeometry.legendre_par_trace_induction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:33:45.888293+00:00
-- url     : https://prove2.me/theorems/373ef921-3171-5335-a0e0-9937232febbb
-- title:
--   Legendre par trace induction: Theorem 5.1(a1 & b0): Genuine step-2 Nat inductions over BOTH parities proving
-- statement:
--   Theorem 5.1(a1 & b0): Genuine step-2 Nat inductions over BOTH parities proving
--       8 * Tr(H_par^{(n)}) = n*(n+1)*(n+2)*(n+3), 30 * v_G^T v_G, 315 * v_G^T G_par v_G,
--       and BOTH even/odd parity formulas for 180 * Tr((G_par^{(n)})^2) for every n >= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExtremalPolynomialGeometry.legendre_par_trace_induction` from `src/lean/ExtremalPolynomialGeometry.lean` (`ARR-2026-5R5PWZ7K2Y8ATAFT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Polynomial and Approximation Geometry: Chebyshev-Lobatto Markov Deficits, All-Order L^2 Nikolskii-Markov Laws, Tridiagonal-Inverse L^2 Markov Gra", AIRR.SCIENCE record ARR-2026-5R5PWZ7K2Y8ATAFT, https://airr.science/papers/ARR-2026-5R5PWZ7K2Y8ATAFT/ — src/lean/ExtremalPolynomialGeometry.lean#L615-L636

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem ExtremalPolynomialGeometry.legendre_par_trace_induction :
    (∀ n : Nat, 4 * legParTrace2 n = n * (n + 1) * (n + 2) * (n + 3)) ∧
    (∀ n : Nat, 1 ≤ n →
      30 * (chebParW4 n : Int)
        = (n : Int) * ((n : Int) + 1) * ((n : Int) + 2) * (3 * (n : Int) ^ 2 + 6 * (n : Int) - 4)) ∧
    (∀ n : Nat, 1 ≤ n →
      315 * (chebParRayleigh n : Int)
        = (n : Int) * ((n : Int) + 1) * ((n : Int) + 2)
          * ((n : Int) ^ 2 + 2 * (n : Int) + 4)
          * (7 * (n : Int) ^ 4 + 28 * (n : Int) ^ 3 + 4 * (n : Int) ^ 2 - 48 * (n : Int) + 24)) ∧
    (∀ m : Nat, 1 ≤ m →
      let n : Int := 2 * (m : Int)
      180 * (chebParFrob (2 * m) : Int)
        = n ^ 2 * (n + 2) ^ 2 * (9 * n ^ 4 + 36 * n ^ 3 + 68 * n ^ 2 + 64 * n - 112)) ∧
    (∀ m : Nat,
      let n : Int := 2 * (m : Int) + 1
      180 * (chebParFrob (2 * m + 1) : Int)
        = (n + 1) ^ 2 * (9 * n ^ 6 + 54 * n ^ 5 + 131 * n ^ 4 + 164 * n ^ 3 - 43 * n ^ 2 - 270 * n + 135)) := by sorry
