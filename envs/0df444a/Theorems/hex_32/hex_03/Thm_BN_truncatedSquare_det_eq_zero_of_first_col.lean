-- Prove2me | Theorems.hex_32.hex_03.Thm_BN_truncatedSquare_det_eq_zero_of_first_col
-- name    : BN.truncatedSquare_det_eq_zero_of_first_col
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:37:00.332425+00:00
-- url     : https://prove2.me/theorems/3203b35b-e666-4db1-bce6-2f3891acba3c
-- title:
--   BN: truncated Square det eq zero of first col
-- statement:
--   TN10. Every square minor that includes column `0` vanishes.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L213-L218
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L213-L218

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

theorem BN.truncatedSquare_det_eq_zero_of_first_col {k r : ℕ} [NeZero k] [NeZero r]
    {a t : Fin k → ℝ} (ha : Monotone a) (h : t 0 < a 0)
    (I : Fin r → Fin k) (J : Fin r → Fin k) (hJ : J 0 = 0) :
    ((truncatedSquare a t).submatrix I J).det = 0 := by sorry
