-- Prove2me | Theorems.hex_43.hex_3d.Thm_SubspaceTheorem_det_one_kernel_eq_zero
-- name    : SubspaceTheorem.det_one_kernel_eq_zero
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-11-27T10:13:40.889792+00:00
-- url     : https://prove2.me/theorems/433d78a5-fc3f-54a7-9f5a-86b1a6884a8f
-- title:
--   Unimodular Matrix Has Trivial Kernel
-- statement:
--   Let $F$ be a field and let $M \in M_n(F)$ be a matrix with $\det(M) = 1$. Then $M$ has trivial kernel: the only vector $\mathbf{v} \in F^n$ satisfying $M\mathbf{v} = \mathbf{0}$ is $\mathbf{v} = \mathbf{0}$.
--
--   This captures the linear-independence property of a unimodular system of linear forms: when the $n \times n$ coefficient matrix has determinant $1$, the forms are automatically linearly independent over $F$, so no nontrivial solution lies in all of their kernels simultaneously. This is used in the Subspace Theorem to guarantee that solutions satisfying all linear constraints are constrained to proper rational subspaces.
--
--   **Formalization Note** `M.det = 1` implies $M$ is invertible, so `M.mulVec` is injective as a linear map. The conclusion follows from injectivity of `M.mulVec` together with `M.mulVec 0 = 0`.
-- source:
--   Standard linear algebra; building block in Schmidt, Diophantine Approximation, Springer 1980, Chapter VI.

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false

namespace SubspaceTheorem

theorem det_one_kernel_eq_zero
    (n : ℕ) (F : Type*) [Field F]
    (M : Matrix (Fin n) (Fin n) F)
    (hdet : M.det = 1) :
    ∀ v : Fin n → F, M.mulVec v = 0 → v = 0 := by sorry

end SubspaceTheorem
