-- Prove2me | Theorems.hex_2d.hex_92.Thm_BN_IsTotallyNonneg_mul
-- name    : BN.IsTotallyNonneg.mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:11:31.133042+00:00
-- url     : https://prove2.me/theorems/2d92070c-7703-5287-b810-a63c0ac0a59a
-- title:
--   Is Totally Nonneg: mul
-- statement:
--   The Is Totally Nonneg construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L934-L950
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L934-L950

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

theorem BN.IsTotallyNonneg.mul {l m n : Type*}
    [LinearOrder l] [LinearOrder m] [LinearOrder n]
    [Fintype m] [DecidableEq m]
    {A : Matrix l m ℝ} {B : Matrix m n ℝ}
    (hA : IsTotallyNonneg A) (hB : IsTotallyNonneg B) :
    IsTotallyNonneg (A * B) := by sorry
