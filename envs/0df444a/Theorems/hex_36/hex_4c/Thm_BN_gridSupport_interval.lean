-- Prove2me | Theorems.hex_36.hex_4c.Thm_BN_gridSupport_interval
-- name    : BN.gridSupport_interval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:16:02.549436+00:00
-- url     : https://prove2.me/theorems/364c459c-1e97-509a-b4e9-5dba3b3bc8e9
-- title:
--   BN: grid Support interval
-- statement:
--   The BN construction uses the grid Support interval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L1255-L1271
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L1255-L1271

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

theorem BN.gridSupport_interval {r c : ℕ} (hr : 0 < r) (a : Fin r → ℝ) (t : Fin c → ℝ)
    {N : ℕ} (_hN : 0 < N) (i : Fin r) (j : Fin c)
    (hne : (gridSupport hr a t N i j).Nonempty) :
    gridSupport hr a t N i j =
      Icc (min' (gridSupport hr a t N i j) hne) (max' (gridSupport hr a t N i j) hne) := by sorry
