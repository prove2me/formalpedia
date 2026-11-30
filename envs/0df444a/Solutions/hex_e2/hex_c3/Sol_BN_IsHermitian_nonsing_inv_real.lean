-- Prove2me | solution 1 for BN.IsHermitian.nonsing_inv_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:01:08.13675+00:00
-- url     : https://prove2.me/submissions/1f4d1b4c-e24f-4cee-8950-603522746d7b

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim

set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset
namespace BN
namespace IsHermitian
theorem _root_.solution {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (_hU : IsUnit A) :
    A⁻¹.IsHermitian := by
  rw [isHermitian_iff_isSymm] at hA ⊢
  change (A⁻¹)ᵀ = A⁻¹
  rw [transpose_nonsing_inv, hA]
end IsHermitian
end BN
