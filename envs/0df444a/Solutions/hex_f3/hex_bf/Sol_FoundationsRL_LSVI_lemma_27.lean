-- Prove2me | solution 1 for FoundationsRL.LSVI.lemma_27
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:41:23.677054+00:00
-- url     : https://prove2.me/submissions/0dc57fae-f45d-49a7-a888-83d8e9d5b2f2

import Mathlib
import Definitions.hex_a8.hex_48.Def_FoundationsRL_LSVI_EpisodicMDP
import Definitions.hex_dd.hex_0b.Def_FoundationsRL_LSVI_IsLowRank
import Definitions.hex_1e.hex_f7.Def_FoundationsRL_LSVI_IsLSVITrace
import Definitions.hex_d4.hex_b5.Def_FoundationsRL_LSVI_IsLSVIUCBRun
import Definitions.hex_18.hex_a4.Def_FoundationsRL_LSVI_Aux
import Theorems.hex_0d.hex_12.Thm_FoundationsRL_LSVI_conc_event_prob
import Theorems.hex_0a.hex_6f.Thm_FoundationsRL_LSVI_conc_to_regression

open MeasureTheory ProbabilityTheory
open FoundationsRL.LSVI

universe u v w

lemma l27_exists_c (K : ℝ) : ∃ c₁ : ℝ, 1 ≤ c₁ ∧
    ∀ c : ℝ, c₁ ≤ c → 4 * K * (1 + Real.log (1 + c)) + 16 / Real.log 2 ≤ c := by
  refine ⟨(12 * |K| + 30) ^ 2, ?_, ?_⟩
  · nlinarith [abs_nonneg K]
  intro c hc
  have hK := abs_nonneg K
  have hc0 : 0 ≤ c := le_trans (by positivity) hc
  set u := Real.sqrt (1 + c) with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = 1 + c := Real.sq_sqrt (by linarith)
  have hupos : 0 < u := Real.sqrt_pos.2 (by linarith)
  have hlog : Real.log (1 + c) ≤ 2 * u := by
    have h1 : Real.log (1 + c) = 2 * Real.log u := by
      rw [← hu2, Real.log_pow]; push_cast; ring
    have h2 := Real.log_le_sub_one_of_pos hupos
    linarith
  have hlog2 : 16 / Real.log 2 ≤ 24 := by
    have := Real.log_two_gt_d9
    rw [div_le_iff₀ (by linarith)]; linarith
  have hub : 12 * |K| + 30 ≤ u := by
    rw [hu]
    calc 12 * |K| + 30 = Real.sqrt ((12 * |K| + 30) ^ 2) := by
          rw [Real.sqrt_sq (by positivity)]
      _ ≤ Real.sqrt (1 + c) := Real.sqrt_le_sqrt (by linarith)
  have hKl : 4 * K * (1 + Real.log (1 + c)) ≤ 4 * |K| * (1 + 2 * u) := by
    have hl0 : 0 ≤ Real.log (1 + c) := Real.log_nonneg (by linarith)
    calc 4 * K * (1 + Real.log (1 + c)) ≤ 4 * |K| * (1 + Real.log (1 + c)) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          linarith [le_abs_self K]
      _ ≤ 4 * |K| * (1 + 2 * u) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  nlinarith

theorem solution :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, c₀ ≤ c → ∃ C : ℝ,
      ∀ {S : Type u} {A : Type v} [Countable S]
        {d H T : ℕ} (M : EpisodicMDP S A)
        (ϕ : S → A → EuclideanSpace ℝ (Fin d)) (δ : ℝ)
        {Ω : Type w} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›) (st : ℕ → ℕ → Ω → S) (rw : ℕ → ℕ → Ω → ℝ)
        (θhat : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d)) (pol : ℕ → ℕ → S → Ω → A),
        IsLowRank M H ϕ → 0 < δ →
        IsLSVIUCBRun M ϕ (c * (d : ℝ) ^ 2 * Real.log ((H : ℝ) * T / δ)) (2 * Real.sqrt d) H T
          μ 𝓕 st rw θhat pol →
        μ {ω | ∃ t ∈ Finset.Icc 1 T, ∃ h ∈ Finset.Icc 1 H,
            C * (d : ℝ) ^ 2 * Real.log ((H : ℝ) * T / δ) <
              ∑ i ∈ Finset.Ico 1 t,
                (inner ℝ (ϕ (st i h ω) (pol i h (st i h ω) ω)) (θhat t h ω) -
                  M.bellman h
                    (Qbar ϕ (c * (d : ℝ) ^ 2 * Real.log ((H : ℝ) * T / δ)) H
                      (fun j k => st j k ω) (fun j k => pol j k (st j k ω) ω)
                      (fun j k => θhat j k ω) t (h + 1))
                    (st i h ω) (pol i h (st i h ω) ω)) ^ 2}
          ≤ ENNReal.ofReal δ := by

  obtain ⟨K, hK, hconc⟩ := conc_event_prob.{u, v, w}
  obtain ⟨c₁, hc₁1, hc₁⟩ := l27_exists_c K
  refine ⟨c₁, by linarith, fun c hc => ⟨4 * K * (1 + Real.log (1 + c)), ?_⟩⟩
  intro S A _ d H T M ϕ δ Ω _ μ _ 𝓕 st rw θhat pol hM hδ hrun
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact (prob_le_one).trans (by rw [ENNReal.one_le_ofReal]; exact hδ1)
  have hc0 : 0 ≤ c := by linarith
  have hlogc : 0 ≤ Real.log (1 + c) := Real.log_nonneg (by linarith)
  have hC0 : 0 ≤ 4 * K * (1 + Real.log (1 + c)) := by positivity
  rcases lt_or_ge (H * T) 2 with hHT | hHT
  ·
    have hempty : {ω | ∃ t ∈ Finset.Icc 1 T, ∃ h ∈ Finset.Icc 1 H,
        4 * K * (1 + Real.log (1 + c)) * (d : ℝ) ^ 2 * Real.log ((H : ℝ) * T / δ) <
          ∑ i ∈ Finset.Ico 1 t,
            (inner ℝ (ϕ (st i h ω) (pol i h (st i h ω) ω)) (θhat t h ω) -
              M.bellman h
                (Qbar ϕ (c * (d : ℝ) ^ 2 * Real.log ((H : ℝ) * T / δ)) H
                  (fun j k => st j k ω) (fun j k => pol j k (st j k ω) ω)
                  (fun j k => θhat j k ω) t (h + 1))
                (st i h ω) (pol i h (st i h ω) ω)) ^ 2} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and,
        not_lt]
      intro t ht h hh
      rw [Finset.mem_Icc] at ht hh
      have hT1 : T = 1 := by
        rcases Nat.lt_or_ge 1 T with h1 | h1
        · exfalso; have : 1 * 2 ≤ H * T := Nat.mul_le_mul (le_trans hh.1 hh.2) h1; omega
        · omega
      have hH1 : H = 1 := by
        rcases Nat.lt_or_ge 1 H with h1 | h1
        · exfalso; have : 2 * 1 ≤ H * T := Nat.mul_le_mul h1 (by omega); omega
        · omega
      have ht1 : t = 1 := by omega
      subst ht1
      simp only [Finset.Ico_self, Finset.sum_empty]
      have hL : 0 ≤ Real.log ((H : ℝ) * T / δ) := by
        rw [hT1, hH1]; push_cast
        apply Real.log_nonneg; rw [le_div_iff₀ hδ]; linarith
      positivity
    rw [hempty]; simp
  have hH : 1 ≤ H := by
    rcases Nat.eq_zero_or_pos H with h0 | h0
    · simp [h0] at hHT
    · exact h0
  set L := Real.log ((H : ℝ) * T / δ) with hLdef
  have hL : Real.log 2 ≤ L := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hδ]
    have : (2 : ℝ) ≤ (H : ℝ) * T := by exact_mod_cast hHT
    nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL0 : 0 < L := lt_of_lt_of_le hlog2 hL
  set R := c * (d : ℝ) ^ 2 * L with hRdef
  set C₁ := 4 * K * (1 + Real.log (1 + c)) with hC₁def
  have hcC : C₁ + 16 / Real.log 2 ≤ c := hc₁ c hc
  set B := K * (1 + Real.log (1 + c)) * (d : ℝ) ^ 2 * L with hBdef
  have hB0 : 0 ≤ B := by positivity
  have hdd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ d := by exact_mod_cast h0
      nlinarith
  have h4B : 4 * B + 16 * d ≤ R := by
    have e1 : 4 * B = C₁ * (d : ℝ) ^ 2 * L := by rw [hBdef, hC₁def]; ring
    have e2 : 16 * (d : ℝ) ≤ 16 / Real.log 2 * ((d : ℝ) ^ 2 * L) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      have : (d : ℝ) * Real.log 2 ≤ (d : ℝ) ^ 2 * L := by
        calc (d : ℝ) * Real.log 2 ≤ (d : ℝ) * L := by
              exact mul_le_mul_of_nonneg_left hL (by positivity)
          _ ≤ (d : ℝ) ^ 2 * L := mul_le_mul_of_nonneg_right hdd hL0.le
      nlinarith
    have e3 : (C₁ + 16 / Real.log 2) * ((d : ℝ) ^ 2 * L) ≤ c * ((d : ℝ) ^ 2 * L) :=
      mul_le_mul_of_nonneg_right hcC (by positivity)
    rw [hRdef, e1]
    nlinarith
  have hP1 := hconc M ϕ R (2 * Real.sqrt d) δ c μ 𝓕 st rw θhat pol hM hHT hδ hδ1 (by linarith) hrun
  refine le_trans (measure_mono ?_) (hP1.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  intro ω hω
  obtain ⟨t, ht, h, hh, hlt⟩ := hω
  by_contra hn
  have hcω : ConcEvent M ϕ H T (fun j k => st j k ω) (fun j k => rw j k ω)
      (fun j k => pol j k (st j k ω) ω) R B := by
    by_contra h'; exact hn h'
  have := conc_to_regression M ϕ hM R B hB0 h4B (fun j k => st j k ω)
      (fun j k => rw j k ω) (fun j k => θhat j k ω) (fun j k y => pol j k y ω) (hrun.trace ω)
      hcω t ht h hh
  have e1 : 4 * B = C₁ * (d : ℝ) ^ 2 * L := by rw [hBdef, hC₁def]; ring
  rw [e1] at this
  exact absurd this (not_le.2 hlt)
