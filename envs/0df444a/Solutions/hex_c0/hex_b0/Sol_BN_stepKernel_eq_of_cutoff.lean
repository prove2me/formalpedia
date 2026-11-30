-- Prove2me | solution 1 for BN.stepKernel_eq_of_cutoff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:01:03.142542+00:00
-- url     : https://prove2.me/submissions/0af1f006-8fd1-4800-ac39-b2cafd50be91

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
namespace BN
theorem _root_.solution {n : ℕ} {a t : Fin n → ℝ} (ht : Monotone t)
    (i j : Fin n) :
    stepKernel a t i j = if stepCutoff a t i ≤ (j : ℕ) then (1 : ℝ) else 0 := by
  simp only [stepKernel, stepCutoff]
  by_cases hne : (stepSupport a t i).Nonempty
  · simp only [hne, ↓reduceDIte]
    have hmem : (j ∈ stepSupport a t i) ↔ a i ≤ t j := by
      simp [stepSupport]
    have hmin : ((stepSupport a t i).min' hne : ℕ) ≤ (j : ℕ) ↔ j ∈ stepSupport a t i := by
      constructor
      · intro hj
        have hj' : (stepSupport a t i).min' hne ≤ j := Nat.cast_le.mp hj
        have hminmem := min'_mem (stepSupport a t i) hne
        simp only [stepSupport, mem_filter, mem_univ, true_and] at hminmem
        have : a i ≤ t j := hminmem.trans (ht hj')
        simpa [stepSupport] using this
      · intro hj
        exact Nat.cast_le.mpr ((stepSupport a t i).min'_le j hj)
    by_cases haij : a i ≤ t j
    · simp [haij, hmin, hmem]
    · simp [haij, hmin, hmem]
  · simp only [hne, ↓reduceDIte]
    have : ¬ a i ≤ t j := by
      intro hij
      exact hne ⟨j, by simp [stepSupport, hij]⟩
    have : ¬ n ≤ (j : ℕ) := not_le.mpr j.isLt
    simp [this, ‹¬ a i ≤ t j›]
end BN
