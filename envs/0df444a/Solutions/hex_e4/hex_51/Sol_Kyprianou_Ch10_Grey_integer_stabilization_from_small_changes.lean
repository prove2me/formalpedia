-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.integer_stabilization_from_small_changes
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-06T15:06:48.646151+00:00
-- url     : https://prove2.me/submissions/91edff4e-66b5-46c4-b219-5f27c1c78027

import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology


theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (Z : ℕ → Ω → ℝ≥0∞)
    (hMono : ∀ᵐ w ∂P, Monotone (fun n => Z n w))
    (e : ℕ → ℝ≥0∞) (hE : Tendsto e atTop (nhds 0))
    (hDiff : ∀ n k : ℕ, n ≤ k → P {w | Z n w ≠ Z k w} ≤ e n) :
    ∀ᵐ w ∂P, ∃ n : ℕ, ∀ k ≥ n, Z k w = Z n w := by
  have key : ∀ n, P {w | Monotone (fun m => Z m w) ∧ ∃ k, Z n w ≠ Z (n + k) w} ≤ e n := by
    intro n
    have hset : {w | Monotone (fun m => Z m w) ∧ ∃ k, Z n w ≠ Z (n + k) w}
        = ⋃ k, {w | Monotone (fun m => Z m w) ∧ Z n w ≠ Z (n + k) w} := by
      ext w; simp only [mem_setOf_eq, mem_iUnion]
      constructor
      · rintro ⟨h1, k, hk⟩; exact ⟨k, h1, hk⟩
      · rintro ⟨k, h1, hk⟩; exact ⟨h1, k, hk⟩
    have hmono : Monotone (fun k => {w | Monotone (fun m => Z m w) ∧ Z n w ≠ Z (n + k) w}) := by
      intro a b hab w hw
      refine ⟨hw.1, ?_⟩
      have h1 : Z n w ≤ Z (n + a) w := hw.1 (Nat.le_add_right n a)
      have h2 : Z (n + a) w ≤ Z (n + b) w := hw.1 (Nat.add_le_add_left hab n)
      have hlt : Z n w < Z (n + a) w := lt_of_le_of_ne h1 hw.2
      exact ne_of_lt (lt_of_lt_of_le hlt h2)
    rw [hset, hmono.measure_iUnion]
    refine iSup_le fun k => ?_
    exact (measure_mono fun w hw => hw.2).trans (hDiff n (n + k) (Nat.le_add_right n k))
  have hC : P {w | Monotone (fun m => Z m w) ∧ ∀ n, ∃ k, Z n w ≠ Z (n + k) w} = 0 := by
    refine le_antisymm ?_ bot_le
    refine ge_of_tendsto' hE fun n => ?_
    refine (measure_mono ?_).trans (key n)
    intro w hw
    exact ⟨hw.1, hw.2 n⟩
  filter_upwards [hMono, measure_eq_zero_iff_ae_notMem.mp hC] with w hw hw'
  by_contra hne
  push_neg at hne
  apply hw'
  refine ⟨hw, fun n => ?_⟩
  obtain ⟨k, hk, hk'⟩ := hne n
  refine ⟨k - n, ?_⟩
  rw [Nat.add_sub_cancel' hk]
  exact fun h => hk' h.symm

