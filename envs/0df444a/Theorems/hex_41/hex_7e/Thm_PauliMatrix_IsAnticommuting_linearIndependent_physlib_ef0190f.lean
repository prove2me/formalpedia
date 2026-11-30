-- Prove2me | Theorems.hex_41.hex_7e.Thm_PauliMatrix_IsAnticommuting_linearIndependent_physlib_ef0190f
-- name    : PauliMatrix.IsAnticommuting.linearIndependent_physlib_ef0190f
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T04:45:20.478878+00:00
-- url     : https://prove2.me/theorems/417e77d2-b0fd-5a78-8ae5-8a727ea4ac46
-- title:
--   The identity and Pauli-type anticommuting generators are linearly independent
-- statement:
--   Let $A_a$ be complex $2\times2$ matrices indexed by a set $J$ with decidable equality. Assume $A_aA_b+A_bA_a=2\delta_{ab}I_2$ for all $a,b\in J$, where $\delta_{ab}$ is the Kronecker delta and $I_2$ is the identity matrix. Assume $J$ is finite and contains at least two indices. Introduce an index $\ast$ outside $J$, put $B_\ast=I_2$, and put $B_a=A_a$ for $a\in J$. For any complex coefficients $c_j$,
--
--   $$
--   \sum_{j\in J\sqcup\{\ast\}}c_jB_j=0\quad\Longrightarrow\quad c_j=0\ \text{for every }j\in J\sqcup\{\ast\}.
--   $$
--
--   Linear independence in the ambient matrix space gives the bound on the number of generators.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/PhyslibAlpha/Relativity/PauliMatrices/Anticommuting.lean#L94-L110

import Definitions.hex_39.hex_d5.Def_PhyslibAlpha_Relativity_PauliMatrices_Anticommuting
import Definitions.hex_67.hex_b6.Def_Physlib_Mathematics_KroneckerDelta_Basic
import Definitions.hex_63.hex_d7.Def_Physlib_Relativity_PauliMatrices_Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation

/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez
-/

/-!

# Three anticommuting matrices are the most `2 × 2` can hold

## i. Overview

A family `τ` of `2 × 2` complex matrices is anticommuting when `τ_a τ_b + τ_b τ_a = 2 δ_ab 1`:
each `τ_a` squares to `1` and two different ones anticommute. Conjugating `τ_a` by another
member reverses its sign, so every member is traceless, and the trace pairs the members with
each other and with `1` orthonormally. Together with `1` they are linearly independent in the
four dimensional space of `2 × 2` matrices, so such a family has at most three members. The
Pauli matrices `σ1, σ2, σ3` attain the bound: they are a maximal anticommuting family, one for
each axis of space.

## ii. Key results

- `IsAnticommuting` : the relation `τ_a τ_b + τ_b τ_a = 2 δ_ab 1`.
- `IsAnticommuting.trace_mul`, `IsAnticommuting.trace_eq_zero` : the trace pairing.
- `IsAnticommuting.linearIndependent` : the members together with `1` are independent.
- `IsAnticommuting.card_le_three` : an anticommuting family has at most three members.
- `isAnticommuting_pauliMatrix` : the Pauli matrices are anticommuting.
- `isGreatest_card_isAnticommuting` : the largest anticommuting family has three members.

## iii. Table of contents

- A. Anticommuting families
- B. At most three members
- C. The Pauli matrices attain the bound

## iv. References

* W. Pauli, *Zur Quantenmechanik des magnetischen Elektrons*, Z. Phys. 43 (1927) 601–623.

-/

open PauliMatrix

open Matrix

/-!

## A. Anticommuting families

-/

variable {ι : Type*} [DecidableEq ι] {τ : ι → Matrix (Fin 2) (Fin 2) ℂ} (hτ : IsAnticommuting τ)

include hτ

/-!

## B. At most three members

-/

theorem PauliMatrix.IsAnticommuting.linearIndependent_physlib_ef0190f [Fintype ι] [Nontrivial ι] :
    LinearIndependent ℂ (fun o : Option ι => o.elim (1 : Matrix (Fin 2) (Fin 2) ℂ) τ) := by sorry
