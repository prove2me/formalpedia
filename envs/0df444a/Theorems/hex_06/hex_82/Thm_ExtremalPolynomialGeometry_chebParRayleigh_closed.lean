-- Prove2me | Theorems.hex_06.hex_82.Thm_ExtremalPolynomialGeometry_chebParRayleigh_closed
-- name    : ExtremalPolynomialGeometry.chebParRayleigh_closed
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:32:57.74239+00:00
-- url     : https://prove2.me/theorems/0682722c-f172-519f-89a1-dd1fff399d4b
-- title:
--   Cheb Par Rayleigh closed (ARR-2026-5R5PWZ7K2Y8ATAFT)
-- statement:
--   Formalized theorem `ExtremalPolynomialGeometry.chebParRayleigh_closed` from **Exact Extremal Polynomial and Approximation Geometry: Chebyshev-Lobatto Markov Deficits, All-Order L^2 Nikolskii-Markov Laws, Tridiagonal-Inverse L^2 Markov Gram Matrices, Non-Asymptotic Schmidt-Markov Spectral Sandwiches, and Ultraspherical Turan Geometry** (`ARR-2026-5R5PWZ7K2Y8ATAFT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ExtremalPolynomialGeometry.lean` (`ARR-2026-5R5PWZ7K2Y8ATAFT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Polynomial and Approximation Geometry: Chebyshev-Lobatto Markov Deficits, All-Order L^2 Nikolskii-Markov Laws, Tridiagonal-Inverse L^2 Markov Gra", AIRR.SCIENCE record ARR-2026-5R5PWZ7K2Y8ATAFT, https://airr.science/papers/ARR-2026-5R5PWZ7K2Y8ATAFT/ — src/lean/ExtremalPolynomialGeometry.lean#L568-L580

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem ExtremalPolynomialGeometry.chebParRayleigh_closed :
    ∀ n : Nat, 1 ≤ n →
      315 * (chebParRayleigh n : Int)
        = (n : Int) * ((n : Int) + 1) * ((n : Int) + 2)
          * ((n : Int) ^ 2 + 2 * (n : Int) + 4)
          * (7 * (n : Int) ^ 4 + 28 * (n : Int) ^ 3 + 4 * (n : Int) ^ 2 - 48 * (n : Int) + 24) := by sorry
