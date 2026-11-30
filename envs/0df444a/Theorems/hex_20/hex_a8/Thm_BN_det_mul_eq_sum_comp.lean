-- Prove2me | Theorems.hex_20.hex_a8.Thm_BN_det_mul_eq_sum_comp
-- name    : BN.det_mul_eq_sum_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:21.79859+00:00
-- url     : https://prove2.me/theorems/20a85329-9b6d-4e11-8193-3d46700df7e0
-- title:
--   BN: det mul eq sum comp
-- statement:
--   The BN construction uses the det mul eq sum comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L850-L881
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L850-L881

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

theorem BN.det_mul_eq_sum_comp {k m : ℕ}
    (P : Matrix (Fin k) (Fin m) ℝ) (Q : Matrix (Fin m) (Fin k) ℝ) :
    (P * Q).det =
      ∑ p : Fin k → Fin m, (P.submatrix id p).det * ∏ i, Q (p i) i := by sorry
