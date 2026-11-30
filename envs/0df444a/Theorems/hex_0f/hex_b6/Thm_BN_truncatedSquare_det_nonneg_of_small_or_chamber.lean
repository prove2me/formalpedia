-- Prove2me | Theorems.hex_0f.hex_b6.Thm_BN_truncatedSquare_det_nonneg_of_small_or_chamber
-- name    : BN.truncatedSquare_det_nonneg_of_small_or_chamber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:09:13.503603+00:00
-- url     : https://prove2.me/theorems/0fb64aa7-66da-45f4-b3f8-62d4dc3ddba6
-- title:
--   BN: truncated Square det nonneg of small or chamber
-- statement:
--   Square truncated determinants of size at most three, plus the two vanishing
--   chambers of size at least four.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L486-L502
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L486-L502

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

theorem BN.truncatedSquare_det_nonneg_of_small_or_chamber {n : ℕ}
    {a t : Fin n → ℝ} (ha : Monotone a) (ht : Monotone t)
    (h : n ≤ 3 ∨ (∃ _ : NeZero n, t 0 ≤ a 0) ∨
      (∃ _ : NeZero n, a (finLast n) ≤ t 0)) :
    0 ≤ (truncatedSquare a t).det := by sorry
