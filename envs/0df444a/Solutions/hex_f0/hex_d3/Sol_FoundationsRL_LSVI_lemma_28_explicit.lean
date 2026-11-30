-- Prove2me | solution 1 for FoundationsRL.LSVI.lemma_28_explicit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:45:01.260365+00:00
-- url     : https://prove2.me/submissions/89f996d2-35ff-4c81-a5dc-f6b93844bdd4

import Mathlib
import Definitions.hex_a8.hex_48.Def_FoundationsRL_LSVI_EpisodicMDP
import Definitions.hex_dd.hex_0b.Def_FoundationsRL_LSVI_IsLowRank
import Definitions.hex_1e.hex_f7.Def_FoundationsRL_LSVI_IsLSVITrace
import Definitions.hex_d4.hex_b5.Def_FoundationsRL_LSVI_IsLSVIUCBRun
import Definitions.hex_18.hex_a4.Def_FoundationsRL_LSVI_Aux
import Theorems.hex_e2.hex_fe.Thm_FoundationsRL_LSVI_step_optimism

open MeasureTheory ProbabilityTheory
open FoundationsRL.LSVI

theorem solution {S A : Type*} [Countable S] {d H T : ℕ} (M : EpisodicMDP S A)
    (ϕ : S → A → EuclideanSpace ℝ (Fin d)) (δ C₁ c : ℝ) (s : ℕ → ℕ → S) (r : ℕ → ℕ → ℝ)
    (θhat : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (pol : ℕ → ℕ → S → A)
    (hC₁ : 0 ≤ C₁) (hc : C₁ + 16 / Real.log 2 ≤ c)
    (hM : IsLowRank M H ϕ) (hHT : 2 ≤ H * T) (hδ : 0 < δ) (hδ1 : δ < 1)
    (htr : IsLSVITrace ϕ (c * (d : ℝ) ^ 2 * Real.log ((H : ℝ) * T / δ)) (2 * Real.sqrt d) H T
      s r θhat pol)
    (hreg : ∀ t ∈ Finset.Icc 1 T, ∀ h ∈ Finset.Icc 1 H,
      ∑ i ∈ Finset.Ico 1 t,
          (inner ℝ (ϕ (s i h) (pol i h (s i h))) (θhat t h) -
            M.bellman h
              (Qbar ϕ (c * (d : ℝ) ^ 2 * Real.log ((H : ℝ) * T / δ)) H s
                (fun j k => pol j k (s j k)) θhat t (h + 1))
              (s i h) (pol i h (s i h))) ^ 2
        ≤ C₁ * (d : ℝ) ^ 2 * Real.log ((H : ℝ) * T / δ)) :
    ∀ t ∈ Finset.Icc 1 T, ∀ h ∈ Finset.Icc 1 H, ∀ x b,
      |inner ℝ (ϕ x b) (θhat t h) -
          M.bellman h
            (Qbar ϕ (c * (d : ℝ) ^ 2 * Real.log ((H : ℝ) * T / δ)) H s
              (fun j k => pol j k (s j k)) θhat t (h + 1)) x b| ≤
        Real.sqrt ((C₁ + 16 / Real.log 2) * (d : ℝ) ^ 2 * Real.log ((H : ℝ) * T / δ)) *
          ellNorm (gram ϕ s (fun j k => pol j k (s j k)) t h) (ϕ x b) ∧
      M.Qstar H h x b ≤
        Qbar ϕ (c * (d : ℝ) ^ 2 * Real.log ((H : ℝ) * T / δ)) H s
          (fun j k => pol j k (s j k)) θhat t h x b := by
  set L := Real.log ((H : ℝ) * T / δ) with hLdef
  set R := c * (d : ℝ) ^ 2 * L with hRdef
  set a : ℕ → ℕ → A := fun j k => pol j k (s j k) with ha
  have hH : 1 ≤ H := by
    rcases Nat.eq_zero_or_pos H with h0 | h0
    · simp [h0] at hHT
    · exact h0
  have hT : 1 ≤ T := by
    rcases Nat.eq_zero_or_pos T with h0 | h0
    · simp [h0] at hHT
    · exact h0
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : Real.log 2 ≤ L := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hδ]
    have : (2 : ℝ) ≤ (H : ℝ) * T := by exact_mod_cast hHT
    nlinarith
  have hL0 : 0 < L := lt_of_lt_of_le hlog2 hL
  set B := C₁ * (d : ℝ) ^ 2 * L with hBdef
  have hd16 : 16 * (d : ℝ) ≤ 16 / Real.log 2 * (d : ℝ) ^ 2 * L := by
    have hdd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · simp [h0]
      · have : (1 : ℝ) ≤ d := by exact_mod_cast h0
        nlinarith
    have h1 : (d : ℝ) * Real.log 2 ≤ (d : ℝ) ^ 2 * L :=
      mul_le_mul hdd hL hlog2.le (by positivity)
    rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hlog2]
    nlinarith
  have hB16 : B + 16 * d ≤ (C₁ + 16 / Real.log 2) * (d : ℝ) ^ 2 * L := by
    rw [hBdef]; nlinarith
  have hBR : B + 16 * d ≤ R := by
    refine le_trans hB16 ?_
    rw [hRdef]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) hL0.le
  have hR0 : 0 ≤ R := le_trans (by positivity) hBR
  have hball : ∀ t ∈ Finset.Icc 1 T, ∀ h ∈ Finset.Icc 1 H, ‖θhat t h‖ ≤ 2 * Real.sqrt d := by
    intro t ht h hh
    have := (htr t ht h hh).1
    simpa [mem_closedBall_zero_iff] using this

  have hopt : ∀ t ∈ Finset.Icc 1 T, ∀ n h, H + 1 - n ≤ h → 1 ≤ h →
      ∀ x b, M.Qstar H h x b ≤ Qbar ϕ R H s a θhat t h x b := by
    intro t ht n
    induction n with
    | zero =>
      intro h hh _ x b
      have hq : M.Qstar H h = fun _ _ => 0 := by
        rw [EpisodicMDP.Qstar, if_neg (by omega)]
      have hb : Qbar ϕ R H s a θhat t h x b = 0 := by
        unfold Qbar; rw [if_neg (by omega)]
      rw [hq, hb]
    | succ n ih =>
      intro h hh h1 x b
      by_cases hn : H + 1 - n ≤ h
      · exact ih h hn h1 x b
      · have hhI : h ∈ Finset.Icc 1 H := Finset.mem_Icc.2 ⟨h1, by omega⟩
        exact (step_optimism M ϕ hM R B hR0 s a θhat t h hhI (hball t ht h hhI)
          (ih (h + 1) (by omega) (by omega)) (hreg t ht h hhI)).2 hBR x b
  intro t ht h hh x b
  obtain ⟨hh1, hhH⟩ := Finset.mem_Icc.1 hh
  have hst := step_optimism M ϕ hM R B hR0 s a θhat t h hh (hball t ht h hh)
    (hopt t ht (H + 1) (h + 1) (by omega) (by omega)) (hreg t ht h hh)
  refine ⟨le_trans (hst.1 x b) ?_, hopt t ht (H + 1) h (by omega) hh1 x b⟩
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hB16) (Real.sqrt_nonneg _)
