-- Prove2me | Theorems.hex_04.hex_06.Thm_ExtremalPolynomialGeometry_cheb_step1
-- name    : ExtremalPolynomialGeometry.cheb_step1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:33:33.895597+00:00
-- url     : https://prove2.me/theorems/040652ff-be75-5b75-b658-63550d384209
-- title:
--   Cheb step1 (ARR-2026-5R5PWZ7K2Y8ATAFT)
-- statement:
--   Formalized theorem `ExtremalPolynomialGeometry.cheb_step1` from **Exact Extremal Polynomial and Approximation Geometry: Chebyshev-Lobatto Markov Deficits, All-Order L^2 Nikolskii-Markov Laws, Tridiagonal-Inverse L^2 Markov Gram Matrices, Non-Asymptotic Schmidt-Markov Spectral Sandwiches, and Ultraspherical Turan Geometry** (`ARR-2026-5R5PWZ7K2Y8ATAFT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ExtremalPolynomialGeometry.lean` (`ARR-2026-5R5PWZ7K2Y8ATAFT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Polynomial and Approximation Geometry: Chebyshev-Lobatto Markov Deficits, All-Order L^2 Nikolskii-Markov Laws, Tridiagonal-Inverse L^2 Markov Gra", AIRR.SCIENCE record ARR-2026-5R5PWZ7K2Y8ATAFT, https://airr.science/papers/ARR-2026-5R5PWZ7K2Y8ATAFT/ — src/lean/ExtremalPolynomialGeometry.lean#L858-L873

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem ExtremalPolynomialGeometry.cheb_step1 (x : Int) :
    ∀ a : Nat,
      chebT (a + 1) x = x * chebT a x - (1 - x ^ 2) * chebU0 a x ∧
      chebU0 (a + 1) x = chebT a x + x * chebU0 a x := by sorry
