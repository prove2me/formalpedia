-- Prove2me | solution 1 for BN.gridK_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:38:07.159157+00:00
-- url     : https://prove2.me/submissions/a78e879a-d9f8-4f5b-9848-489ae4063b9e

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
import Theorems.hex_9d.hex_5c.Thm_BN_gridH2_apply

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
open Finset Filter Metric
noncomputable section
namespace BN
theorem _root_.solution {r c : ℕ} (hr : 0 < r) (a : Fin r → ℝ) (t : Fin c → ℝ)
    (N : ℕ) (i : Fin r) (j : Fin c) :
    gridK hr a t N i j =
      gridDelta hr a t N ^ 2 *
        ∑ ℓ : Fin (N + 1), ∑ k : Fin (N + 1),
          if a i ≤ gridPt hr a t N k ∧ k ≤ ℓ ∧ gridPt hr a t N ℓ ≤ t j then
            (1 : ℝ) else 0 := by
  set δ := gridDelta hr a t N
  have hD : ∀ p q : Fin (N + 1), gridD hr a t N p q = if p = q then δ else 0 := by
    intro p q; simp [gridD, diagonal, δ]
  have h1 : ∀ k,
      (gridH1 hr a t N * gridD hr a t N) i k = gridH1 hr a t N i k * δ := by
    intro k
    simp only [mul_apply, hD, mul_ite, mul_zero]
    trans ∑ x : Fin (N + 1), if x = k then gridH1 hr a t N i k * δ else 0
    · refine sum_congr rfl fun x _ => ?_
      split_ifs with hx <;> simp [hx]
    · change ∑ x ∈ (univ : Finset (Fin (N + 1))),
          ite (x = k) (gridH1 hr a t N i k * δ) 0 = _
      simp [sum_ite_eq]
  have h2 : ∀ p,
      (gridH1 hr a t N * gridD hr a t N * gridH2 N) i p =
        δ * ∑ k : Fin (N + 1), gridH1 hr a t N i k * gridH2 N k p := by
    intro p
    change ∑ k, (gridH1 hr a t N * gridD hr a t N) i k * gridH2 N k p = _
    simp_rw [h1]
    have hk : ∀ k, gridH1 hr a t N i k * δ * gridH2 N k p =
        δ * (gridH1 hr a t N i k * gridH2 N k p) := fun k => by ring
    simp_rw [hk]
    exact (mul_sum univ (fun k => gridH1 hr a t N i k * gridH2 N k p) δ).symm
  have h3 : ∀ q,
      (gridH1 hr a t N * gridD hr a t N * gridH2 N * gridD hr a t N) i q =
        δ ^ 2 * ∑ k : Fin (N + 1), gridH1 hr a t N i k * gridH2 N k q := by
    intro q
    change ∑ p, (gridH1 hr a t N * gridD hr a t N * gridH2 N) i p * gridD hr a t N p q = _
    simp_rw [h2, hD]
    have hite : ∀ p,
        (δ * ∑ k : Fin (N + 1), gridH1 hr a t N i k * gridH2 N k p) *
            (if p = q then δ else 0) =
          if p = q then
            (δ * ∑ k : Fin (N + 1), gridH1 hr a t N i k * gridH2 N k q) * δ
          else 0 := by
      intro p
      split_ifs with hp <;> simp [hp]
    simp_rw [hite]
    have : ∑ p ∈ (univ : Finset (Fin (N + 1))),
        ite (p = q) ((δ * ∑ k : Fin (N + 1), gridH1 hr a t N i k * gridH2 N k q) * δ) 0 =
        (δ * ∑ k : Fin (N + 1), gridH1 hr a t N i k * gridH2 N k q) * δ := by
      simp [sum_ite_eq]
    rw [this]
    ring
  change ∑ q, (gridH1 hr a t N * gridD hr a t N * gridH2 N * gridD hr a t N) i q *
      gridH3 hr a t N q j = _
  simp_rw [h3]
  have hswap :
      ∑ q : Fin (N + 1),
          (δ ^ 2 * ∑ k : Fin (N + 1), gridH1 hr a t N i k * gridH2 N k q) *
            gridH3 hr a t N q j =
        δ ^ 2 * ∑ q : Fin (N + 1), ∑ k : Fin (N + 1),
          gridH1 hr a t N i k * gridH2 N k q * gridH3 hr a t N q j := by
    have hq : ∀ q,
        (δ ^ 2 * ∑ k : Fin (N + 1), gridH1 hr a t N i k * gridH2 N k q) *
            gridH3 hr a t N q j =
          δ ^ 2 * ∑ k : Fin (N + 1),
            gridH1 hr a t N i k * gridH2 N k q * gridH3 hr a t N q j := by
      intro q
      rw [mul_assoc, sum_mul]
    simp_rw [hq, ← mul_sum]
  rw [hswap]
  refine congrArg (fun t => δ ^ 2 * t) ?_
  refine sum_congr rfl fun ℓ _ => sum_congr rfl fun k _ => ?_
  by_cases hak : a i ≤ gridPt hr a t N k
  · by_cases hkl : k ≤ ℓ
    · by_cases hℓt : gridPt hr a t N ℓ ≤ t j
      · simp [gridH1, gridH3, stepKernel, gridH2_apply, hak, hkl, hℓt]
      · simp [gridH1, gridH3, stepKernel, gridH2_apply, hak, hkl, hℓt]
    · simp [gridH1, gridH3, stepKernel, gridH2_apply, hak, hkl]
  · simp [gridH1, gridH3, stepKernel, gridH2_apply, hak]
end BN
