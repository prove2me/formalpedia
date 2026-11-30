-- Prove2me | solution 1 for FoundationsML.MultiClass.levy_distance_bclt_rate_n_quarter
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:36:52.250128+00:00
-- url     : https://prove2.me/submissions/145028db-03af-469d-b949-372d2aaf8087

import Mathlib
import Theorems.hex_58.hex_b7.Thm_FoundationsML_MultiClass_levy_distance_uniform_rademacher_bound
import Theorems.hex_92.hex_a2.Thm_FoundationsML_MultiClass_rademacher_average_le_two_uniform_deviation_add

open MeasureTheory ProbabilityTheory Finset

theorem solution {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure S) [IsProbabilityMeasure P] (F : ι → S → ℝ) (hFm : ∀ j, Measurable (F j))
    (M : ℝ) (hM : 0 < M) (hFb : ∀ j x, |F j x| ≤ M) (C₀ : ℝ)
    (hBCLT : ∀ n : ℕ, 0 < n →
      ∫ X, ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, F j (X i) - ∫ x, F j x ∂P|
          ∂(Measure.pi fun _ : Fin n => P) ≤ C₀ / Real.sqrt n) :
    let Lev : (ℝ → ℝ) → (ℝ → ℝ) → ℝ := fun G H =>
      sInf {ε : ℝ | 0 < ε ∧ ∀ y, G y ≤ H (y + ε) + ε ∧ H y ≤ G (y + ε) + ε}
    let D : (n : ℕ) → (Fin n → S) → ℝ := fun n X => ⨆ j : ι, Lev
      (fun y => (1 / (n : ℝ)) * ((Finset.univ.filter fun i => F j (X i) ≤ y).card : ℝ))
      (fun y => (P {x | F j x ≤ y}).toReal)
    (∀ n : ℕ, 0 < n → ∀ t : ℝ, 0 < t →
      (Measure.pi fun _ : Fin n => P)
        {X | Real.sqrt ((8 * C₀ + 4 * M) / Real.sqrt n + 4 * M / Real.sqrt n) + t / Real.sqrt n ≤
          D n X} ≤ ENNReal.ofReal (Real.exp (-2 * t ^ 2))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ u : ℝ, ∀ n : ℕ, 0 < n →
      (Measure.pi fun _ : Fin n => P) {X | u ≤ (n : ℝ) ^ ((1 : ℝ) / 4) * D n X} ≤
        ENNReal.ofReal ε) := by
  classical
  intro Lev D
  have part1 : ∀ n : ℕ, 0 < n → ∀ t : ℝ, 0 < t →
      (Measure.pi fun _ : Fin n => P)
        {X | Real.sqrt ((8 * C₀ + 4 * M) / Real.sqrt n + 4 * M / Real.sqrt n) + t / Real.sqrt n ≤
          D n X} ≤ ENNReal.ofReal (Real.exp (-2 * t ^ 2)) := by
    intro n hn t ht
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
    have hK := FoundationsML.MultiClass.levy_distance_uniform_rademacher_bound P F hFm M hM hFb n hn t ht
    have hDS := FoundationsML.MultiClass.rademacher_average_le_two_uniform_deviation_add P F hFm M hFb n hn
    have hB := hBCLT n hn
    dsimp only at hK
    refine le_trans (measure_mono ?_) hK
    intro X hX
    simp only [Set.mem_ofPred_eq] at hX ⊢
    set R := ∫ X, (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * F j (X i)|
        ∂(Measure.pi fun _ : Fin n => P) with hR
    have hR4 : 4 * R ≤ (8 * C₀ + 4 * M) / Real.sqrt n := by
      have : R ≤ 2 * (C₀ / Real.sqrt n) + M / Real.sqrt n :=
        hDS.trans (add_le_add (mul_le_mul_of_nonneg_left hB (by norm_num)) le_rfl)
      rw [add_div, show 8 * C₀ / Real.sqrt n = 4 * (2 * (C₀ / Real.sqrt n)) by ring,
        show 4 * M / Real.sqrt n = 4 * (M / Real.sqrt n) by ring]
      linarith
    have hsq : 2 * Real.sqrt (R + M / Real.sqrt n) ≤
        Real.sqrt ((8 * C₀ + 4 * M) / Real.sqrt n + 4 * M / Real.sqrt n) := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by norm_num)]
      refine Real.sqrt_le_sqrt ?_
      have : 4 * M / Real.sqrt n = 4 * (M / Real.sqrt n) := by ring
      linarith
    exact le_trans (by linarith) hX
  refine ⟨part1, ?_⟩
  intro ε hε
  by_cases hε1 : 1 ≤ ε
  · refine ⟨0, fun n hn => ?_⟩
    exact prob_le_one.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hε1)
  push Not at hε1
  set t : ℝ := Real.sqrt (-Real.log ε / 2) + 1 with ht_def
  have ht : 0 < t := by positivity
  have hexp : Real.exp (-2 * t ^ 2) ≤ ε := by
    have hl : 0 ≤ -Real.log ε / 2 := by
      have := Real.log_neg hε hε1; linarith
    have hs := Real.sq_sqrt hl
    have hs0 := Real.sqrt_nonneg (-Real.log ε / 2)
    calc Real.exp (-2 * t ^ 2) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.2 (by
          rw [ht_def]; nlinarith)
      _ = ε := Real.exp_log hε
  refine ⟨Real.sqrt (8 * C₀ + 8 * M) + t, fun n hn => ?_⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  set r : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hn' _
  have hrr : Real.sqrt (Real.sqrt n) = r := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hn'.le, hr]; norm_num
  have hr1 : r ≤ Real.sqrt n := by
    rw [← hrr]
    have h1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
    calc Real.sqrt (Real.sqrt n) ≤ Real.sqrt (Real.sqrt n) * Real.sqrt (Real.sqrt n) :=
          le_mul_of_one_le_right (Real.sqrt_nonneg _) (Real.one_le_sqrt.2 h1)
      _ = Real.sqrt n := Real.mul_self_sqrt hsn.le
  refine le_trans (measure_mono ?_) ((part1 n hn t ht).trans (ENNReal.ofReal_le_ofReal hexp))
  intro X hX
  simp only [Set.mem_ofPred_eq] at hX ⊢
  have e1 : Real.sqrt ((8 * C₀ + 4 * M) / Real.sqrt n + 4 * M / Real.sqrt n) =
      Real.sqrt (8 * C₀ + 8 * M) / r := by
    rw [← hrr, ← Real.sqrt_div' _ hsn.le]; congr 1; ring
  have e2 : t / Real.sqrt n ≤ t / r := div_le_div_of_nonneg_left ht.le hr0 hr1
  have hD : (Real.sqrt (8 * C₀ + 8 * M) + t) / r ≤ D n X := by
    rw [div_le_iff₀ hr0]; linarith [hX, mul_comm r (D n X)]
  rw [e1]
  calc Real.sqrt (8 * C₀ + 8 * M) / r + t / Real.sqrt n ≤ Real.sqrt (8 * C₀ + 8 * M) / r + t / r := by
        linarith
    _ = (Real.sqrt (8 * C₀ + 8 * M) + t) / r := by ring
    _ ≤ D n X := hD
