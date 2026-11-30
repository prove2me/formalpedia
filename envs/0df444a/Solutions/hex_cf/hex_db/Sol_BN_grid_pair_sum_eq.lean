-- Prove2me | solution 1 for BN.grid_pair_sum_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:27:44.167034+00:00
-- url     : https://prove2.me/submissions/73f50ea0-c592-40d8-b575-195a4d9a888c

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
import Theorems.hex_06.hex_58.Thm_BN_gridPt_mono

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
open Finset Filter Metric
noncomputable section
namespace BN
theorem _root_.solution {r c : ℕ} (hr : 0 < r) (a : Fin r → ℝ) (t : Fin c → ℝ)
    (N : ℕ) (i : Fin r) (j : Fin c) :
    (∑ ℓ : Fin (N + 1), ∑ k : Fin (N + 1),
        (if a i ≤ gridPt hr a t N k ∧ k ≤ ℓ ∧ gridPt hr a t N ℓ ≤ t j then
          (1 : ℝ) else 0)) =
      ∑ ℓ ∈ gridSupport hr a t N i j, ∑ k ∈ gridSupport hr a t N i j,
        (if k ≤ ℓ then (1 : ℝ) else 0) := by
  have hx : Monotone (gridPt hr a t N) := gridPt_mono hr a t N
  have hiff : ∀ k ℓ : Fin (N + 1),
      (a i ≤ gridPt hr a t N k ∧ k ≤ ℓ ∧ gridPt hr a t N ℓ ≤ t j) ↔
        (k ∈ gridSupport hr a t N i j ∧ ℓ ∈ gridSupport hr a t N i j ∧ k ≤ ℓ) := by
    intro k ℓ
    simp only [gridSupport, mem_filter, mem_univ, true_and]
    constructor
    · intro ⟨hak, hkl, hℓt⟩
      exact ⟨⟨hak, le_trans (hx hkl) hℓt⟩, ⟨le_trans hak (hx hkl), hℓt⟩, hkl⟩
    · intro ⟨⟨hak, _⟩, ⟨_, hℓt⟩, hkl⟩
      exact ⟨hak, hkl, hℓt⟩
  have hinner :
      (∑ ℓ : Fin (N + 1), ∑ k : Fin (N + 1),
          (if a i ≤ gridPt hr a t N k ∧ k ≤ ℓ ∧ gridPt hr a t N ℓ ≤ t j then
            (1 : ℝ) else 0)) =
        ∑ ℓ : Fin (N + 1), ∑ k : Fin (N + 1),
          (if k ∈ gridSupport hr a t N i j ∧ ℓ ∈ gridSupport hr a t N i j ∧ k ≤ ℓ then
            (1 : ℝ) else 0) := by
    refine sum_congr rfl fun ℓ _ => sum_congr rfl fun k _ => ?_
    simp [hiff]
  rw [hinner]
  have hsplit :
      ∀ ℓ, (∑ k : Fin (N + 1),
          (if k ∈ gridSupport hr a t N i j ∧ ℓ ∈ gridSupport hr a t N i j ∧ k ≤ ℓ then
            (1 : ℝ) else 0)) =
        if ℓ ∈ gridSupport hr a t N i j then
          ∑ k : Fin (N + 1),
            (if k ∈ gridSupport hr a t N i j ∧ k ≤ ℓ then (1 : ℝ) else 0)
        else 0 := by
    intro ℓ
    split_ifs with hℓ <;> simp [hℓ]
  simp_rw [hsplit]
  rw [← sum_filter, filter_univ_mem]
  refine sum_congr rfl fun ℓ _ => ?_
  have ksplit :
      ∀ k, (if k ∈ gridSupport hr a t N i j ∧ k ≤ ℓ then (1 : ℝ) else 0) =
        if k ∈ gridSupport hr a t N i j then
          (if k ≤ ℓ then (1 : ℝ) else 0) else 0 := by
    intro k
    split_ifs <;> simp_all
  simp_rw [ksplit]
  rw [← sum_filter, filter_univ_mem]
end BN
