-- Prove2me | solution 1 for FoundationsRL.LSVI.lemma_28
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:45:02.10332+00:00
-- url     : https://prove2.me/submissions/2f6e06e7-4341-4abf-850a-c924459d5d86

import Mathlib
import Definitions.hex_a8.hex_48.Def_FoundationsRL_LSVI_EpisodicMDP
import Definitions.hex_dd.hex_0b.Def_FoundationsRL_LSVI_IsLowRank
import Definitions.hex_1e.hex_f7.Def_FoundationsRL_LSVI_IsLSVITrace
import Theorems.hex_f0.hex_d3.Thm_FoundationsRL_LSVI_lemma_28_explicit

open MeasureTheory

open FoundationsRL.LSVI

universe u v

theorem solution :
    ∀ C₁ : ℝ, ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, c₀ ≤ c →
      ∀ {S : Type u} {A : Type v} [Countable S] {d H T : ℕ} (M : EpisodicMDP S A)
        (ϕ : S → A → EuclideanSpace ℝ (Fin d)) (δ : ℝ) (s : ℕ → ℕ → S) (r : ℕ → ℕ → ℝ)
        (θhat : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (pol : ℕ → ℕ → S → A),
        IsLowRank M H ϕ → 2 ≤ H * T → 0 < δ → δ < 1 →
        IsLSVITrace ϕ (c * (d : ℝ) ^ 2 * Real.log ((H : ℝ) * T / δ)) (2 * Real.sqrt d) H T
          s r θhat pol →
        (∀ t ∈ Finset.Icc 1 T, ∀ h ∈ Finset.Icc 1 H,
          ∑ i ∈ Finset.Ico 1 t,
              (inner ℝ (ϕ (s i h) (pol i h (s i h))) (θhat t h) -
                M.bellman h
                  (Qbar ϕ (c * (d : ℝ) ^ 2 * Real.log ((H : ℝ) * T / δ)) H s
                    (fun j k => pol j k (s j k)) θhat t (h + 1))
                  (s i h) (pol i h (s i h))) ^ 2
            ≤ C₁ * (d : ℝ) ^ 2 * Real.log ((H : ℝ) * T / δ)) →
        ∀ t ∈ Finset.Icc 1 T, ∀ h ∈ Finset.Icc 1 H, ∀ x b,
          |inner ℝ (ϕ x b) (θhat t h) -
              M.bellman h
                (Qbar ϕ (c * (d : ℝ) ^ 2 * Real.log ((H : ℝ) * T / δ)) H s
                  (fun j k => pol j k (s j k)) θhat t (h + 1)) x b| ≤
            Real.sqrt (c₀ * (d : ℝ) ^ 2 * Real.log ((H : ℝ) * T / δ)) *
              ellNorm (gram ϕ s (fun j k => pol j k (s j k)) t h) (ϕ x b) ∧
          M.Qstar H h x b ≤
            Qbar ϕ (c * (d : ℝ) ^ 2 * Real.log ((H : ℝ) * T / δ)) H s
              (fun j k => pol j k (s j k)) θhat t h x b := by
  intro C₁
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨max C₁ 0 + 16 / Real.log 2, by positivity, ?_⟩
  intro c hc S A _ d H T M ϕ δ s r θhat pol hM hHT hδ hδ1 htr hreg
  have hL0 : 0 ≤ Real.log ((H : ℝ) * T / δ) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hδ]
    have : (2 : ℝ) ≤ (H : ℝ) * T := by exact_mod_cast hHT
    nlinarith
  have hreg' : ∀ t ∈ Finset.Icc 1 T, ∀ h ∈ Finset.Icc 1 H,
      ∑ i ∈ Finset.Ico 1 t,
          (inner ℝ (ϕ (s i h) (pol i h (s i h))) (θhat t h) -
            M.bellman h
              (Qbar ϕ (c * (d : ℝ) ^ 2 * Real.log ((H : ℝ) * T / δ)) H s
                (fun j k => pol j k (s j k)) θhat t (h + 1))
              (s i h) (pol i h (s i h))) ^ 2
        ≤ max C₁ 0 * (d : ℝ) ^ 2 * Real.log ((H : ℝ) * T / δ) := by
    intro t ht h hh
    refine le_trans (hreg t ht h hh) ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hL0
  exact lemma_28_explicit M ϕ δ (max C₁ 0) c s r θhat pol (le_max_right _ _) hc hM hHT hδ hδ1
    htr hreg'
