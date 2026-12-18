-- Prove2me | solution 1 for NLTMGauged.corollary_5
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:43:09.5315+00:00
-- url     : https://prove2.me/submissions/692b3890-d8e1-428e-b40f-122da7a1a1ea
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_e4.hex_c1.Def_NLTMGauged_Circuit
import Definitions.hex_c3.hex_43.Def_NLTMGauged_Soundness
import Theorems.hex_3e.hex_d8.Thm_NLTMGauged_theorem_3
import Theorems.hex_73.hex_b8.Thm_NLTMGauged_theorem_4

open Matrix

open NLTMGauged

theorem solution :
    ∃ (S : Set ℕ) (m : ℕ → ℕ) (h : (N : ℕ) → Fin (m N) → QOp (Fin N)),
      S.Infinite ∧ (∀ N ∈ S, ∀ i, IsLocalTerm (h N i)) ∧
      (∃ ℓ : ℕ, ∀ N ∈ S, TermsLocal (h N) ℓ) ∧
      (∀ N ∈ S, matKer (hamOf (h N)) ≠ ⊥) ∧
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ N ∈ S, c₁ * N ≤ m N ∧ (m N : ℝ) ≤ c₂ * N) ∧
      ∃ ε κ c : ℝ, 0 < ε ∧ 0 < κ ∧ 0 < c ∧
        ∀ dmax : ℕ, 2 ≤ dmax → ∃ N₀ : ℕ, ∀ N ∈ S, N₀ ≤ N →
          ∀ ρ : QOp (Fin N), IsDensity ρ → (hamOf (h N) * ρ).trace.re / N ≤ ε →
            MagicDepthGT dmax ρ
              (κ * Real.logb 2 N - 1 / 5 * Real.logb 2 (Real.logb 2 dmax) - c) := by
  obtain ⟨S, m, h, Δs, σs, p, hyp, -, ⟨c₁, c₂, hc₁, hc₁₂, hm⟩, -⟩ := NLTMGauged.theorem_4
  have hyp' := hyp
  obtain ⟨hinf, hlocal, hℓ, hker, hΔ, hσ, -, -, -, hgrow⟩ := hyp'
  set e : ℝ := σs * Δs / 4 with he_def
  have he0 : 0 ≤ e := by positivity
  have he : e < σs * Δs / 2 := by
    have : 0 < σs * Δs := mul_pos hσ hΔ
    linarith
  obtain ⟨ce, hce, n₀, h3⟩ := NLTMGauged.theorem_3 S m h Δs σs p hyp e he0 he
  refine ⟨S, m, h, hinf, hlocal, hℓ, hker, ⟨c₁, c₂, hc₁, hc₁₂, hm⟩, c₁ * e, 1 / 5, ce,
    mul_pos hc₁ (by positivity), by norm_num, hce, ?_⟩
  intro dmax hdmax
  obtain ⟨n₁, hn₁⟩ := hgrow (dmax + 1)
  refine ⟨max (max n₀ n₁) 1, ?_⟩
  intro N hN hN₀ ρ hρ hE
  have hNn₀ : n₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN₀
  have hNn₁ : n₁ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN₀
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN₀
  have hdp : dmax < p N := by
    have := hn₁ N hN hNn₁
    omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hmN : c₁ * N ≤ m N := (hm N hN).1
  have hmpos : (0 : ℝ) < m N := lt_of_lt_of_le (mul_pos hc₁ hNpos) hmN
  have hEm : (hamOf (h N) * ρ).trace.re / m N ≤ e := by
    set E := (hamOf (h N) * ρ).trace.re with hE_def
    rcases le_or_gt E 0 with hE0 | hE0
    · have : E / m N ≤ 0 := div_nonpos_of_nonpos_of_nonneg hE0 hmpos.le
      linarith
    · rw [div_le_iff₀ hmpos]
      rw [div_le_iff₀ hNpos] at hE
      have : E ≤ c₁ * e * N := hE
      nlinarith
  exact h3 N hN hNn₀ dmax hdmax hdp ρ hρ hEm
