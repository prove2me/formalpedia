-- Prove2me | Theorems.hex_36.hex_c5.Thm_BN_gridDelta_tendsto
-- name    : BN.gridDelta_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:22:51.896567+00:00
-- url     : https://prove2.me/theorems/36c51633-e81f-5b56-a1ea-13b60b7fb016
-- title:
--   BN: grid Delta tendsto
-- statement:
--   The BN construction uses the grid Delta tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L1469-L1472
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L1469-L1472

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
open Finset Filter Metric
noncomputable section

theorem BN.gridDelta_tendsto {r c : ℕ} (hr : 0 < r) (a : Fin r → ℝ) (t : Fin c → ℝ) :
    Tendsto (fun n : ℕ => gridDelta hr a t (n + 1)) atTop (nhds 0) := by sorry
