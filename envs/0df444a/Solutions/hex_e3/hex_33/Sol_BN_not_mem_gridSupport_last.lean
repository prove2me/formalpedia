-- Prove2me | solution 1 for BN.not_mem_gridSupport_last
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:38:23.30426+00:00
-- url     : https://prove2.me/submissions/33bbe93e-f77f-4586-8c05-38f3cb30fd7d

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
import Theorems.hex_b4.hex_d9.Thm_BN_gridXMax_gt_t
import Theorems.hex_98.hex_94.Thm_BN_gridPt_last

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
open Finset Filter Metric
noncomputable section
namespace BN
theorem _root_.solution {r c : ℕ} (hr : 0 < r) (a : Fin r → ℝ) (t : Fin c → ℝ)
    {N : ℕ} (hN : 0 < N) (i : Fin r) (j : Fin c) :
    Fin.last N ∉ gridSupport hr a t N i j := by
  intro h
  have htj : gridPt hr a t N (Fin.last N) ≤ t j := (mem_filter.mp h).2.2
  rw [gridPt_last hr a t hN] at htj
  exact (not_le_of_gt (gridXMax_gt_t hr a t j)) htj
end BN
