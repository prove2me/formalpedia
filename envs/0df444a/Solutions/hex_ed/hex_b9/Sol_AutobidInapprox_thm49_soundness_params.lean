-- Prove2me | solution 1 for AutobidInapprox.thm49_soundness_params
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:13:06.509383+00:00
-- url     : https://prove2.me/submissions/6a1fad81-8151-4d33-b0ad-101fe4eb5716

import Mathlib
import Definitions.hex_2d.hex_47.Def_AutobidInapprox_WelfareCspInstance
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Theorems.hex_f3.hex_ed.Thm_AutobidInapprox_thm49_soundness
import Theorems.hex_1a.hex_84.Thm_AutobidInapprox_thm49_params

noncomputable section
open Classical
open AutobidInapprox

theorem solution (d : ℕ) (L ι : Type) [Fintype L] [Nonempty L] [Fintype ι]
    (hd : 1 ≤ d) (hS : 2 ≤ Fintype.card L) (hC : 1 ≤ Fintype.card ι)
    (cl : ι → Finset (Fin d × L)) (ε c s α : ℝ) (hε : 0 < ε) (hε2 : ε < 1 / 2) (hc : 0 < c)
    (hcε : c * ε ≤ 1) (hcs : 1 + c * s = (1 + ε) / (1 - ε ^ 2)) (hα : 0 ≤ α)
    (M lam K η β μ : ℝ) (hM : M = 1 / ε) (hlam : lam = 2 * d / ε)
    (hK : K = lam * M * (Fintype.card L - 1) / ε)
    (hη : η = ε * Fintype.card ι / (d * (Fintype.card L * M + K)))
    (hβ : β = min (ε ^ 2) (η * M)) (hμ : μ = ε ^ 2) (T : ℕ)
    (m : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → ℝ)
    (x : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → (Fin d × Option L) ⊕ (ι × Fin 2) → ℝ)
    (hresp : (wcspInstance d L ι cl η M K ε).IsResponsive T α β μ m x)
    (h3 : ∀ s' : ℝ, 0 < s' → ∀ i, ∀ t₁ ∈ Finset.Icc 1 T, ∀ t₂ ∈ Finset.Icc 1 T,
      α * (T : ℝ) < (t₂ : ℝ) - t₁ →
      (∀ τ ∈ Finset.Icc t₁ (t₂ - 1),
        ENNReal.ofReal (1 + s') ≤ (wcspInstance d L ι cl η M K ε).ratio m x i τ) →
      min M ((1 + c * s') * (wcspInstance d L ι cl η M K ε).msafe μ i) ≤
        (1 / ((t₂ : ℝ) - t₁)) * ∑ τ ∈ Finset.Icc (t₁ + 1) t₂, m τ i) :
    ∃ z : Fin d → L, (wcspInstance d L ι cl η M K ε).seqWelfare T x ≤
      ((Finset.univ.filter (fun c => ∃ p ∈ cl c, z p.1 = p.2)).card : ℝ) +
        Fintype.card ι * (1 + 4 * ε + ε * (1 + ε) + 2 * ε / (c * (1 - ε)) + α + 1 / (T : ℝ) +
          s + 3 * ε * (1 + s)) := by
  have hnS : (2 : ℝ) ≤ Fintype.card L := by exact_mod_cast hS
  have hnC : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hC
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hε1 : ε < 1 := by linarith
  have hM0 : 0 < M := by rw [hM]; positivity
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hlam1 : 1 < lam := by
    rw [hlam, lt_div_iff₀ hε]; nlinarith
  have hK0 : 0 < K := by
    rw [hK]; apply div_pos _ hε; apply mul_pos (mul_pos hlam0 hM0); linarith
  have hD0 : 0 < (d : ℝ) * (Fintype.card L * M + K) := by
    apply mul_pos (by linarith); nlinarith
  have hη0 : 0 < η := by rw [hη]; apply div_pos _ hD0; positivity
  have hθ : lam * M * Fintype.card L / K < 1 := by
    rw [div_lt_one hK0, hK, lt_div_iff₀ hε]
    have hA : 0 < lam * M := mul_pos hlam0 hM0
    have hpos : 0 < (Fintype.card L : ℝ) * (1 - ε) - 1 := by nlinarith
    have := mul_pos hA hpos
    nlinarith
  have hεM : 1 + ε < M := by
    rw [hM, lt_div_iff₀ hε]; nlinarith
  have hμ1 : μ < 1 := by rw [hμ]; nlinarith
  have hβε : β ≤ ε ^ 2 := by rw [hβ]; exact min_le_left _ _
  have hβη : β ≤ η * M := by rw [hβ]; exact min_le_right _ _
  obtain ⟨hsval, hcM', hE'⟩ := thm49_params ε c s hε hε1 hc hcε hcs
  have hs0 : 0 < s := by
    rw [hsval]; apply div_pos hε; apply mul_pos hc; linarith
  have hcs' : 1 + c * s = (1 + ε) / (1 - μ) := by rw [hμ]; exact hcs
  rw [← hM] at hcM' hE'
  obtain ⟨z, hz⟩ := thm49_soundness d L ι cl η M K ε α β μ c s lam hη0 hK0 hε hεM hμ hμ1 hβε hβη
    hα hs0 hcs' hcM' hlam1 hθ T m x hresp h3
  refine ⟨z, ?_⟩
  have e1 : η * (d * (Fintype.card L * M + K)) = ε * Fintype.card ι := by
    rw [hη]; field_simp
  have e2 : 2 * (d : ℝ) * Fintype.card ι / lam = ε * Fintype.card ι := by
    rw [hlam]; field_simp
  have e3 : 2 * (Fintype.card ι : ℝ) / M = 2 * ε * Fintype.card ι := by
    rw [hM]; field_simp
  have e4 : (1 + ε) / M = ε * (1 + ε) := by rw [hM]; field_simp
  rw [e1, e2, e3, e4] at hz
  rw [e4] at hE'
  have hE2 := mul_le_mul_of_nonneg_left hE' (by linarith : (0 : ℝ) ≤ Fintype.card ι)
  nlinarith
