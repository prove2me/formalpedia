-- Prove2me | Theorems.hex_35.hex_86.Thm_BN_truncatedSquare_det_eq_zero_of_le_first
-- name    : BN.truncatedSquare_det_eq_zero_of_le_first
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:05:23.010164+00:00
-- url     : https://prove2.me/theorems/3586a3fc-0e33-5c83-877a-6fbf99a5d238
-- title:
--   BN: truncated Square det eq zero of le first
-- statement:
--   The BN construction uses the truncated Square det eq zero of le first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L348-L353
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L348-L353

import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}

theorem BN.truncatedSquare_det_eq_zero_of_le_first {n : ℕ} [NeZero n] {a t : Fin n → ℝ}
    (ha : Monotone a) (h : t 0 ≤ a 0) :
    (truncatedSquare a t).det = 0 := by sorry
