-- Prove2me | Theorems.hex_40.hex_2d.Thm_FiniteEnergyPlane_exists_det_ne_zero_of_span_eq_top
-- name    : FiniteEnergyPlane.exists_det_ne_zero_of_span_eq_top
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-07T17:55:11.909844+00:00
-- url     : https://prove2.me/theorems/402d8751-2210-571b-b7e0-1ca885be9230
-- title:
--   A spanning family of vectors in K^n contains n rows of an invertible matrix
-- statement:
--   Let $K$ be a field, $n\in\mathbb{N}$ and $(g_k)_{k\in\iota}$ a family of vectors in $K^n$ whose span is all of $K^n$. Then there are indices $e_0,\dots,e_{n-1}\in\iota$ such that the $n\times n$ matrix with rows $g_{e_0},\dots,g_{e_{n-1}}$ has nonzero determinant.
--
--   Role: a reusable selection statement for choosing finitely many coordinates (for example evaluation functionals) out of an arbitrary spanning family; used in `FiniteEnergyPlane.exists_supBounded_linearFunctionals_of_linearIndependent`.
--
--   **Formalization Note** The family is `g : ι → Fin n → K` with `Submodule.span K (Set.range g) = ⊤`; the index type `ι` is arbitrary (not assumed finite). The conclusion is `∃ e : Fin n → ι, (Matrix.of fun i j => g (e i) j).det ≠ 0`.
-- source:
--   Elementary linear algebra

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Span.Defs

namespace FiniteEnergyPlane

/-- If a family `g : ι → (Fin n → K)` of vectors spans `Kⁿ`, then one can choose `n` members of it
whose `n × n` matrix has nonzero determinant. -/
theorem exists_det_ne_zero_of_span_eq_top {ι K : Type*} [Field K] {n : ℕ}
    (g : ι → Fin n → K) (hg : Submodule.span K (Set.range g) = ⊤) :
    ∃ e : Fin n → ι, (Matrix.of fun i j => g (e i) j).det ≠ 0 := by
  sorry

end FiniteEnergyPlane
