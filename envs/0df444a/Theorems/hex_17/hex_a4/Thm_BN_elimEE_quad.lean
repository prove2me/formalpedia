-- Prove2me | Theorems.hex_17.hex_a4.Thm_BN_elimEE_quad
-- name    : BN.elimEE_quad
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:27:28.694639+00:00
-- url     : https://prove2.me/theorems/17a42019-4e67-5ced-91aa-10d2b28b4d17
-- title:
--   BN: elim EE quad
-- statement:
--   The BN construction uses the elim EE quad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1307-L1314
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1307-L1314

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
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix

set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset

theorem BN.elimEE_quad (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) (v : Option (Fin k) → ℝ) :
    v ⬝ᵥ (elimEE s t ρ x *ᵥ v) =
      M (Xconfig s t ρ x) idxZ0 idxZ0 * v none * v none +
        (fun i => v (some i)) ⬝ᵥ
          ((M (Xconfig s t ρ x)).submatrix (idxZ (p := p)) (idxZ (p := p)) *ᵥ
            fun i => v (some i)) := by sorry
