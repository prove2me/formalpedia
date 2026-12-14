-- Prove2me | solution 1 for Kakeya.schur_test_ennreal
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:53:08.798223+00:00
-- url     : https://prove2.me/submissions/4bf5d2e1-530e-4ce7-b097-57c80fc6ce56

/-
Kakeya/Operator.lean

The `L²` bound for the (smeared) Kakeya operator, in the finite/discrete setting: for the `N`
equally spaced directions `πi/N` and tubes of width `2h` with `Nh = 1`, the second moment of
the tube averages of `χ_S` is at most `(1 + log N) · |S|`.  No `L²` spaces are needed: the
only function fed to the operator is `χ_S`, so every quantity is a `volume`.
-/
import Mathlib

open scoped MeasureTheory ENNReal NNReal Topology BigOperators
open MeasureTheory Set Topology Finset

namespace Kakeya

/-- `a * b ≤ a^2 + b^2` in `ℝ≥0∞`. -/
lemma ENNReal.mul_le_add_sq (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h
  · calc a * b ≤ b * b := mul_le_mul' h le_rfl
      _ = b ^ 2 := by ring
      _ ≤ a ^ 2 + b ^ 2 := by simp
  · calc a * b ≤ a * a := mul_le_mul' le_rfl h
      _ = a ^ 2 := by ring
      _ ≤ a ^ 2 + b ^ 2 := by simp

end Kakeya


open scoped MeasureTheory ENNReal NNReal Topology BigOperators
open MeasureTheory Set Topology Finset

open Kakeya



theorem solution {ι : Type*} [Fintype ι] {B : ι → ι → ℝ≥0∞}
    (hsym : ∀ i j, B i j = B j i) {M : ℝ≥0∞} (hM : ∀ i, ∑ j, B i j ≤ M) (c : ι → ℝ≥0∞) :
    ∑ i, ∑ j, c i * c j * B i j ≤ 2 * M * ∑ i, c i ^ 2 := by
  have step1 : ∑ i, ∑ j, c i * c j * B i j ≤ ∑ i, ∑ j, (c i ^ 2 + c j ^ 2) * B i j := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    exact mul_le_mul' (ENNReal.mul_le_add_sq (c i) (c j)) le_rfl
  have hrow : ∀ i, ∑ j, (c i ^ 2 + c j ^ 2) * B i j
      = c i ^ 2 * ∑ j, B i j + ∑ j, c j ^ 2 * B i j := by
    intro i
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_mul]
  have hcol : ∑ i, ∑ j, c j ^ 2 * B i j = ∑ j, c j ^ 2 * ∑ i, B i j := by
    rw [Finset.sum_comm]
    exact sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  have hcolM : ∀ j, ∑ i, B i j ≤ M := fun j => by
    have h : ∑ i, B i j = ∑ i, B j i := sum_congr rfl fun i _ => hsym i j
    rw [h]; exact hM j
  have step2 : ∑ i, ∑ j, (c i ^ 2 + c j ^ 2) * B i j ≤ 2 * M * ∑ i, c i ^ 2 := by
    rw [show ∑ i, ∑ j, (c i ^ 2 + c j ^ 2) * B i j
        = (∑ i, c i ^ 2 * ∑ j, B i j) + ∑ j, c j ^ 2 * ∑ i, B i j by
      simp_rw [hrow]; rw [sum_add_distrib, hcol]]
    have hb1 : ∑ i, c i ^ 2 * ∑ j, B i j ≤ M * ∑ i, c i ^ 2 :=
      calc ∑ i, c i ^ 2 * ∑ j, B i j ≤ ∑ i, c i ^ 2 * M :=
            sum_le_sum fun i _ => mul_le_mul' le_rfl (hM i)
        _ = (∑ i, c i ^ 2) * M := (Finset.sum_mul _ _ _).symm
        _ = M * ∑ i, c i ^ 2 := mul_comm _ _
    have hb2 : ∑ j, c j ^ 2 * ∑ i, B i j ≤ M * ∑ i, c i ^ 2 :=
      calc ∑ j, c j ^ 2 * ∑ i, B i j ≤ ∑ j, c j ^ 2 * M :=
            sum_le_sum fun j _ => mul_le_mul' le_rfl (hcolM j)
        _ = (∑ j, c j ^ 2) * M := (Finset.sum_mul _ _ _).symm
        _ = M * ∑ i, c i ^ 2 := mul_comm _ _
    calc (∑ i, c i ^ 2 * ∑ j, B i j) + ∑ j, c j ^ 2 * ∑ i, B i j
        ≤ M * (∑ i, c i ^ 2) + M * (∑ i, c i ^ 2) := add_le_add hb1 hb2
      _ = 2 * M * ∑ i, c i ^ 2 := by ring
  exact step1.trans step2
