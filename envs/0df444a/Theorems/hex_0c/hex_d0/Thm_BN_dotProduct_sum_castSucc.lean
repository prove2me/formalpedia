-- Prove2me | Theorems.hex_0c.hex_d0.Thm_BN_dotProduct_sum_castSucc
-- name    : BN.dotProduct_sum_castSucc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:08:39.180409+00:00
-- url     : https://prove2.me/theorems/0cd08458-6faf-5e7b-977e-8769eb9f7812
-- title:
--   BN: dot Product sum cast Succ
-- statement:
--   The BN construction uses the dot Product sum cast Succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1710-L1714
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1710-L1714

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

theorem BN.dotProduct_sum_castSucc {m : ℕ} (P x : Fin (m + 1) → ℝ) :
    P ⬝ᵥ x =
      (fun i : Fin m => P i.castSucc) ⬝ᵥ (fun j => x j.castSucc) +
        P (Fin.last m) * x (Fin.last m) := by sorry
