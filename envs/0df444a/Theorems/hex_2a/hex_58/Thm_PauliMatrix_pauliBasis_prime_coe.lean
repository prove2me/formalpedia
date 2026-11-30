-- Prove2me | Theorems.hex_2a.hex_58.Thm_PauliMatrix_pauliBasis_prime_coe
-- name    : PauliMatrix.pauliBasis_prime_coe
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T04:45:20.309821+00:00
-- url     : https://prove2.me/theorems/2a58bd4c-66e0-58cd-9e05-7d2f6bf78b1f
-- title:
--   The self-adjoint Pauli basis has the covariant Pauli matrices as its underlying matrices
-- statement:
--   Write $B_\mu$ for the covariant Pauli basis element in the real vector space of self-adjoint complex $2\times2$ matrices. Let $\sigma_\mu$ be the covariant Pauli matrix, and let $\operatorname{mat}$ forget self-adjointness and retain the underlying matrix. For each Lorentz index $\mu\in\{0,1,2,3\}$,
--
--   $$
--   \operatorname{mat}(B_\mu)=\sigma_\mu.
--   $$
--
--   This identifies the basis vectors with the plain matrices used in component calculations.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/PhyslibAlpha/Relativity/PauliMatrices/SelfAdjoint.lean#L61-L63

import Definitions.hex_ae.hex_89.Def_PhyslibAlpha_Relativity_MinkowskiMatrix
import Definitions.hex_c3.hex_20.Def_PhyslibAlpha_Relativity_PauliMatrices_SelfAdjoint
import Definitions.hex_67.hex_b6.Def_Physlib_Mathematics_KroneckerDelta_Basic
import Definitions.hex_1f.hex_93.Def_Physlib_Relativity_MinkowskiMatrix
import Definitions.hex_63.hex_d7.Def_Physlib_Relativity_PauliMatrices_Basic
import Definitions.hex_10.hex_92.Def_Physlib_Relativity_PauliMatrices_SelfAdjoint
import Mathlib.Algebra.Lie.Classical
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity

/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jinzheng Li, Nathaneal Sajan, Joseph Tooby-Smith
-/

/-!
# The covariant Pauli matrices as plain matrices

The Pauli matrices with the vector index lowered, and their completeness relation.

## i. Overview

`Physlib.Relativity.PauliMatrices.SelfAdjoint` carries the Pauli matrices as self-adjoint
matrices and as the basis `pauliBasis'` of the self-adjoint `2 × 2` matrices. Contracting
them against tensor components needs them as plain matrices, which is `pauliLower μ`, the
matrix underlying `pauliSelfAdjoint' μ`; `pauliBasis'_coe` identifies it with the basis vector
and `pauliLower_eq_smul` with `η_{μμ} σ^μ`. The Fierz completeness relation
`sum_pauliLower_mul_pauliLower` then says that these four matrices span the `2 × 2` matrices,
with the trace pairing as the duality and normalisation `2`; it is the relation which turns a
sum over a Lorentz index into a pair of Kronecker deltas on the spinor indices.

## ii. Key results

- `PauliMatrix.pauliLower` : the covariant Pauli matrices as plain matrices.
- `PauliMatrix.pauliBasis'_coe` : they underlie the basis `pauliBasis'`.
- `PauliMatrix.pauliLower_eq_smul` : lowering the index multiplies by the metric entry.
- `PauliMatrix.sum_pauliLower_mul_pauliLower` : the Fierz completeness relation.

## iii. Table of contents

- A. The covariant Pauli matrices as plain matrices

## iv. References

The self-adjoint Pauli matrices and the basis `pauliBasis'` are in
`Physlib.Relativity.PauliMatrices.SelfAdjoint`.

-/

open PauliMatrix

open Matrix Module KroneckerDelta

open Complex

/-!

## A. The covariant Pauli matrices as plain matrices

-/

theorem PauliMatrix.pauliBasis_prime_coe (μ : Fin 1 ⊕ Fin 3) : (pauliBasis' μ).1 = pauliLower μ := by sorry
