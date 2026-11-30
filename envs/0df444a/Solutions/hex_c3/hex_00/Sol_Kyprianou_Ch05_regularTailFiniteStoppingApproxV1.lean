-- Prove2me | solution 1 for Kyprianou.Ch05.regularTailFiniteStoppingApproxV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:11:50.456746+00:00
-- url     : https://prove2.me/submissions/5fe9e502-6654-49e6-8844-c3eac1f250f3

import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic
import Theorems.hex_a7.hex_b9.Thm_Kyprianou_Ch05_countableClockFiniteApproximationV1
import Theorems.hex_ac.hex_6a.Thm_AvramDividend_Classical_chat08_finite_minimum_stopping_times_nat_rec
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Approximate each regular tail by a finite minimum capped at a shrinking horizon. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (T : ℕ → Ω → WithTop ℝ≥0) (hT : ∀ j, IsStoppingTime F (T j))
    (hz : ∀ n, ∀ᵐ w ∂P, (⨅ j : ℕ, T (n + j) w) = 0) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0,
      (∀ n, IsStoppingTime F (τ n)) ∧
      (∀ n w, τ n w ≤ ((1 / ((n : ℝ≥0) + 1) : ℝ≥0) : WithTop ℝ≥0)) ∧
      (∀ᵐ w ∂P, ∀ᶠ n : ℕ in atTop, ∃ j : ℕ, n ≤ j ∧ τ n w = T j w) := by
  classical
  let d (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)
  let e (n : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ n
  have hd (n : ℕ) : 0 < (d n : ℝ≥0∞) :=
    ENNReal.coe_pos.mpr (by dsimp [d]; positivity)
  have he (n : ℕ) : 0 < e n := by
    dsimp [e]
    exact ENNReal.pow_pos (ENNReal.inv_pos.mpr (by simp)) n
  have hmeas (j : ℕ) : Measurable (fun w => (T j w : ℝ≥0∞)) := by
    apply measurable_of_Iic
    intro a
    induction a using WithTop.recTopCoe with
    | top => simp
    | coe r =>
      exact F.le r _ (hT j r)
  have hex (n : ℕ) : ∃ k : ℕ, P {w | ∀ j ≤ k, (d n : ℝ≥0∞) ≤ T (n+j) w} < e n :=
    Kyprianou.Ch05.countableClockFiniteApproximationV1 P
      (fun j w => T (n+j) w) (fun j => hmeas (n+j)) (hz n) (d n) (e n) (hd n) (he n)
  choose k hk using hex
  let m (n : ℕ) : ℕ → Ω → WithTop ℝ≥0 :=
    Nat.rec (fun _ => ⊤) (fun j σ w => min (T (n+j) w) (σ w))
  let τ (n : ℕ) (w : Ω) := min (m n (k n + 1) w) (d n : WithTop ℝ≥0)
  have hm (n l : ℕ) : IsStoppingTime F (m n l) :=
    AvramDividend.Classical.chat08_finite_minimum_stopping_times_nat_rec F
      (fun j => T (n+j)) (fun j => hT (n+j)) l
  have hle (n l : ℕ) (w : Ω) : ∀ j < l, m n l w ≤ T (n+j) w := by
    induction l with
    | zero => simp
    | succ l ih =>
      intro j hj
      change min (T (n+l) w) (m n l w) ≤ T (n+j) w
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
      · exact (min_le_right _ _).trans (ih j h)
      · exact min_le_left _ _
  have hval (n l : ℕ) (w : Ω) : m n l w = ⊤ ∨ ∃ j < l, m n l w = T (n+j) w := by
    induction l with
    | zero => exact Or.inl rfl
    | succ l ih =>
      change min (T (n+l) w) (m n l w) = ⊤ ∨
        ∃ j < l + 1, min (T (n+l) w) (m n l w) = T (n+j) w
      rcases le_total (T (n+l) w) (m n l w) with h | h
      · exact Or.inr ⟨l, Nat.lt_succ_self l, min_eq_left h⟩
      · rw [min_eq_right h]
        rcases ih with h | ⟨j, hj, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨j, hj.trans (Nat.lt_succ_self l), h⟩
  let B (n : ℕ) : Set Ω := {w | ∀ j ≤ k n, (d n : ℝ≥0∞) ≤ T (n+j) w}
  have hsum : (∑' n, P (B n)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (by simp : (2 : ℝ≥0∞) ≠ ⊤)
    rw [← ENNReal.tsum_geometric_two]
    exact ENNReal.tsum_le_tsum (fun n => (hk n).le)
  refine ⟨τ, fun n => (hm n (k n + 1)).min_const (d n), fun n w => min_le_right _ _, ?_⟩
  filter_upwards [ae_eventually_notMem (μ := P) hsum] with w hw
  filter_upwards [hw] with n hn
  obtain ⟨j, hj, hlt⟩ : ∃ j ≤ k n, T (n+j) w < (d n : WithTop ℝ≥0) := by
    have hbad : ¬ (∀ j ≤ k n, (d n : ℝ≥0∞) ≤ T (n+j) w) := hn
    obtain ⟨j, hj⟩ := not_forall.mp hbad
    obtain ⟨hj, h⟩ := Classical.not_imp.mp hj
    exact ⟨j, hj, lt_of_not_ge h⟩
  have hsmall : m n (k n + 1) w < (d n : WithTop ℝ≥0) :=
    (hle n (k n + 1) w j (Nat.lt_succ_of_le hj)).trans_lt hlt
  rcases hval n (k n + 1) w with h | ⟨i, hi, hv⟩
  · exact (not_lt_of_ge (show (d n : WithTop ℝ≥0) ≤ ⊤ from le_top) (h ▸ hsmall)).elim
  · exact ⟨n+i, Nat.le_add_right n i, (min_eq_left hsmall.le).trans hv⟩
