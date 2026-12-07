-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.unbounded_conditioned_density_escapes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T01:47:17.223707+00:00
-- url     : https://prove2.me/submissions/9629220c-d87d-4e0c-966e-390209e9704b

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Data.ENNReal.Inv
import Theorems.hex_75.hex_9d.Thm_Kyprianou_Ch10_Exercise102Repair_conditioned_low_return_density

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

theorem solution
    {Ω ι : Type*} [m : MeasurableSpace Ω] [LinearOrder ι] [Countable ι]
    (P Q : Measure Ω) (past : ι → MeasurableSpace Ω) (hp : Monotone past)
    (hm : ∀ i, past i ≤ m) (D : ι → Ω → ℝ≥0∞)
    (hD : ∀ i, Measurable[past i] (D i))
    (hr : ∀ i (B : Set Ω), MeasurableSet[past i] B →
      Q B = ∫⁻ w in B, D i w ∂P)
    (hQ : Q univ ≤ 1)
    (hUnbounded : ∀ᵐ w ∂Q, ∀ n : ℕ, ∃ i : ι, (n : ℝ≥0∞) ≤ D i w) :
    ∀ᵐ w ∂Q, ∀ b : ℕ, ∃ i : ι, ∀ j : ι, i ≤ j → (b : ℝ≥0∞) < D j w := by
  have oneBound (b : ℕ) :
      ∀ᵐ w ∂Q, ∃ i : ι, ∀ j : ι, i ≤ j → (b : ℝ≥0∞) < D j w := by
    rw [ae_iff]
    let E := {w | ¬ ∃ i : ι, ∀ j : ι, i ≤ j → (b : ℝ≥0∞) < D j w}
    change Q E = 0
    by_contra hn
    obtain ⟨n,hnp,hnlt⟩ := ENNReal.exists_nat_pos_mul_gt hn (ENNReal.natCast_ne_top b)
    have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
    have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hnp.ne'
    let R := {w | ∃ i j : ι, i ≤ j ∧ (n : ℝ≥0∞) ≤ D i w ∧ D j w ≤ (b : ℝ≥0∞)}
    have hER : Q E ≤ Q R := by
      apply measure_mono_ae
      filter_upwards [hUnbounded] with w hw hwE
      obtain ⟨i,hi⟩ := hw n
      have hwN : ¬ ∀ j : ι, i ≤ j → (b : ℝ≥0∞) < D j w :=
        fun h => hwE ⟨i,h⟩
      push_neg at hwN
      obtain ⟨j,hij,hj⟩ := hwN
      exact ⟨i,j,hij,hi,hj⟩
    have hlt : (b : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ < Q E := by
      rw [← div_eq_mul_inv]
      apply (ENNReal.div_lt_iff (Or.inl hn0) (Or.inr (ENNReal.natCast_ne_top b))).2
      simpa [mul_comm] using hnlt
    exact hlt.not_ge (hER.trans (Kyprianou.Ch10.Exercise102Repair.conditioned_low_return_density P Q past hp hm D hD hr
      hQ (b : ℝ≥0∞) (n : ℝ≥0∞) hn0 hnt))
  exact ae_all_iff.2 oneBound
