-- Prove2me | solution 1 for BN.gridK_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:05:32.340929+00:00
-- url     : https://prove2.me/submissions/6eaa21c3-b94d-4c15-a028-88bf5430c9f6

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
import Theorems.hex_95.hex_f7.Thm_BN_gridK_apply_count
import Theorems.hex_36.hex_c5.Thm_BN_gridDelta_tendsto
import Theorems.hex_c1.hex_e4.Thm_BN_gridSupport_mul_delta_tendsto

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
open Finset Filter Metric
noncomputable section
namespace BN
theorem _root_.solution {r c : ℕ} (hr : 0 < r) (a : Fin r → ℝ) (t : Fin c → ℝ)
    (i : Fin r) (j : Fin c) :
    Tendsto (fun n : ℕ => gridK hr a t (n + 1) i j) atTop
      (nhds (2⁻¹ * truncatedSquare a t i j)) := by
  have hδ := gridDelta_tendsto hr a t
  have hm := gridSupport_mul_delta_tendsto hr a t i j
  have hform : ∀ n : ℕ,
      gridK hr a t (n + 1) i j =
        2⁻¹ * ((gridSupport hr a t (n + 1) i j).card * gridDelta hr a t (n + 1)) *
          ((gridSupport hr a t (n + 1) i j).card * gridDelta hr a t (n + 1) +
            gridDelta hr a t (n + 1)) := by
    intro n
    rw [gridK_apply_count]
    ring
  have hlim :
      Tendsto (fun n : ℕ =>
        2⁻¹ * ((gridSupport hr a t (n + 1) i j).card * gridDelta hr a t (n + 1)) *
          ((gridSupport hr a t (n + 1) i j).card * gridDelta hr a t (n + 1) +
            gridDelta hr a t (n + 1)))
        atTop (nhds (2⁻¹ * max (t j - a i) 0 * (max (t j - a i) 0 + 0))) :=
    (tendsto_const_nhds.mul hm).mul (hm.add hδ)
  have heq : 2⁻¹ * max (t j - a i) 0 * (max (t j - a i) 0 + 0) =
      2⁻¹ * truncatedSquare a t i j := by
    simp [truncatedSquare, pow_two]
    ring
  rw [← heq]
  exact hlim.congr fun n => (hform n).symm
end BN
