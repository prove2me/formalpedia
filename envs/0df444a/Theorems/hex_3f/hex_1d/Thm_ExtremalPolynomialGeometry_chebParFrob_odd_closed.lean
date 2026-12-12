-- Prove2me | Theorems.hex_3f.hex_1d.Thm_ExtremalPolynomialGeometry_chebParFrob_odd_closed
-- name    : ExtremalPolynomialGeometry.chebParFrob_odd_closed
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:33:10.108016+00:00
-- url     : https://prove2.me/theorems/3f1d5cff-6f50-5aeb-a63e-fb1c8e3974da
-- title:
--   Cheb Par Frob odd closed (ARR-2026-5R5PWZ7K2Y8ATAFT)
-- statement:
--   Formalized theorem `ExtremalPolynomialGeometry.chebParFrob_odd_closed` from **Exact Extremal Polynomial and Approximation Geometry: Chebyshev-Lobatto Markov Deficits, All-Order L^2 Nikolskii-Markov Laws, Tridiagonal-Inverse L^2 Markov Gram Matrices, Non-Asymptotic Schmidt-Markov Spectral Sandwiches, and Ultraspherical Turan Geometry** (`ARR-2026-5R5PWZ7K2Y8ATAFT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ExtremalPolynomialGeometry.lean` (`ARR-2026-5R5PWZ7K2Y8ATAFT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Polynomial and Approximation Geometry: Chebyshev-Lobatto Markov Deficits, All-Order L^2 Nikolskii-Markov Laws, Tridiagonal-Inverse L^2 Markov Gra", AIRR.SCIENCE record ARR-2026-5R5PWZ7K2Y8ATAFT, https://airr.science/papers/ARR-2026-5R5PWZ7K2Y8ATAFT/ — src/lean/ExtremalPolynomialGeometry.lean#L595-L605

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem ExtremalPolynomialGeometry.chebParFrob_odd_closed :
    ∀ m : Nat,
      let n : Int := 2 * (m : Int) + 1
      180 * (chebParFrob (2 * m + 1) : Int)
        = (n + 1) ^ 2 * (9 * n ^ 6 + 54 * n ^ 5 + 131 * n ^ 4 + 164 * n ^ 3 - 43 * n ^ 2 - 270 * n + 135) := by sorry
