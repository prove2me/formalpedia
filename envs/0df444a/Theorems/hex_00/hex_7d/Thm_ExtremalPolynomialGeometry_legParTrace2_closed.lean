-- Prove2me | Theorems.hex_00.hex_7d.Thm_ExtremalPolynomialGeometry_legParTrace2_closed
-- name    : ExtremalPolynomialGeometry.legParTrace2_closed
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:32:22.63086+00:00
-- url     : https://prove2.me/theorems/007d8420-d923-5130-ad14-bb424c466dd8
-- title:
--   Leg Par Trace2 closed (ARR-2026-5R5PWZ7K2Y8ATAFT)
-- statement:
--   Formalized theorem `ExtremalPolynomialGeometry.legParTrace2_closed` from **Exact Extremal Polynomial and Approximation Geometry: Chebyshev-Lobatto Markov Deficits, All-Order L^2 Nikolskii-Markov Laws, Tridiagonal-Inverse L^2 Markov Gram Matrices, Non-Asymptotic Schmidt-Markov Spectral Sandwiches, and Ultraspherical Turan Geometry** (`ARR-2026-5R5PWZ7K2Y8ATAFT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ExtremalPolynomialGeometry.lean` (`ARR-2026-5R5PWZ7K2Y8ATAFT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Polynomial and Approximation Geometry: Chebyshev-Lobatto Markov Deficits, All-Order L^2 Nikolskii-Markov Laws, Tridiagonal-Inverse L^2 Markov Gra", AIRR.SCIENCE record ARR-2026-5R5PWZ7K2Y8ATAFT, https://airr.science/papers/ARR-2026-5R5PWZ7K2Y8ATAFT/ — src/lean/ExtremalPolynomialGeometry.lean#L607-L613

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem ExtremalPolynomialGeometry.legParTrace2_closed :
    ∀ n : Nat, 4 * legParTrace2 n = n * (n + 1) * (n + 2) * (n + 3) := by sorry
