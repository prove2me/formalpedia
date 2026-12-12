-- Prove2me | Theorems.hex_3e.hex_4a.Thm_ExtremalPolynomialGeometry_legParDiagWeightSum_closed
-- name    : ExtremalPolynomialGeometry.legParDiagWeightSum_closed
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:32:28.488935+00:00
-- url     : https://prove2.me/theorems/3e4a8406-fa57-54b7-9e74-82a9ee666ab9
-- title:
--   Leg Par Diag Weight Sum closed (ARR-2026-5R5PWZ7K2Y8ATAFT)
-- statement:
--   Formalized theorem `ExtremalPolynomialGeometry.legParDiagWeightSum_closed` from **Exact Extremal Polynomial and Approximation Geometry: Chebyshev-Lobatto Markov Deficits, All-Order L^2 Nikolskii-Markov Laws, Tridiagonal-Inverse L^2 Markov Gram Matrices, Non-Asymptotic Schmidt-Markov Spectral Sandwiches, and Ultraspherical Turan Geometry** (`ARR-2026-5R5PWZ7K2Y8ATAFT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ExtremalPolynomialGeometry.lean` (`ARR-2026-5R5PWZ7K2Y8ATAFT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Polynomial and Approximation Geometry: Chebyshev-Lobatto Markov Deficits, All-Order L^2 Nikolskii-Markov Laws, Tridiagonal-Inverse L^2 Markov Gra", AIRR.SCIENCE record ARR-2026-5R5PWZ7K2Y8ATAFT, https://airr.science/papers/ARR-2026-5R5PWZ7K2Y8ATAFT/ — src/lean/ExtremalPolynomialGeometry.lean#L638-L650

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem ExtremalPolynomialGeometry.legParDiagWeightSum_closed :
    ∀ n : Nat, 6 * legParDiagWeightSum n = n * (n + 1) * (n + 2) * (n + 3) * (n ^ 2 + 3 * n - 1) := by sorry
