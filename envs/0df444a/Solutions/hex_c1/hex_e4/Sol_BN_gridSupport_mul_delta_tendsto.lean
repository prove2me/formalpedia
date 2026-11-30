-- Prove2me | solution 1 for BN.gridSupport_mul_delta_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:56:23.969393+00:00
-- url     : https://prove2.me/submissions/037efc90-937c-44b6-bd15-2e2677b5fd97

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
import Theorems.hex_2d.hex_92.Thm_BN_IsTotallyNonneg_mul
import Theorems.hex_1c.hex_6f.Thm_BN_gridDelta_nonneg
import Theorems.hex_d1.hex_84.Thm_BN_gridSupport_card_mul_delta_sub_le
import Theorems.hex_36.hex_c5.Thm_BN_gridDelta_tendsto

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
open Finset Filter Metric
noncomputable section
namespace BN
theorem _root_.solution {r c : ℕ} (hr : 0 < r)
    (a : Fin r → ℝ) (t : Fin c → ℝ) (i : Fin r) (j : Fin c) :
    Tendsto
      (fun n : ℕ =>
        (gridSupport hr a t (n + 1) i j).card * gridDelta hr a t (n + 1))
      atTop (nhds (max (t j - a i) 0)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h2δ : Tendsto (fun n : ℕ => (2 : ℝ) * gridDelta hr a t (n + 1)) atTop (nhds 0) := by
    simpa using
      (tendsto_const_nhds (x := (2 : ℝ))).mul (gridDelta_tendsto hr a t)
  filter_upwards [Metric.tendsto_nhds.mp h2δ ε hε] with n hn
  have hN : 0 < n + 1 := Nat.succ_pos _
  have hbound := gridSupport_card_mul_delta_sub_le hr a t hN i j
  have hδnn : 0 ≤ gridDelta hr a t (n + 1) := gridDelta_nonneg hr a t (n + 1)
  have hle : dist
      (((gridSupport hr a t (n + 1) i j).card : ℝ) * gridDelta hr a t (n + 1))
      (max (t j - a i) 0) ≤ 2 * gridDelta hr a t (n + 1) := by
    simpa [Real.dist_eq] using hbound
  have hlt : 2 * gridDelta hr a t (n + 1) < ε := by
    simpa [Real.dist_eq, abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hδnn)] using hn
  exact hle.trans_lt hlt
end BN
