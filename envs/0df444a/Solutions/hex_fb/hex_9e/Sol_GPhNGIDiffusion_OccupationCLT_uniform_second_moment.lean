-- Prove2me | solution 1 for GPhNGIDiffusion.OccupationCLT.uniform_second_moment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:54:33.174162+00:00
-- url     : https://prove2.me/submissions/7f4a48bb-603f-49c5-81dc-622d54a561e1

import Mathlib
import Theorems.hex_91.hex_17.Thm_GPhNGIDiffusion_OccupationCLT_dieker_gao_lyapunov
import Theorems.hex_8f.hex_f5.Thm_GPhNGIDiffusion_OccupationCLT_lyapunov_moment_bound

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem solution {d : ℕ} (M : GPhNGIDiffusion.OccupationCLT.Model d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ≥0 → Ω → GPhNGIDiffusion.OccupationCLT.E d)
    (X : GPhNGIDiffusion.OccupationCLT.E d → ℝ≥0 → Ω → GPhNGIDiffusion.OccupationCLT.E d)
    (hX : GPhNGIDiffusion.OccupationCLT.IsDiffusion M P B X) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : GPhNGIDiffusion.OccupationCLT.E d) (t : ℝ≥0),
      ∫⁻ ω, ‖X x t ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (C * (1 + ‖x‖ ^ 2)) := by
  obtain ⟨V, hV, a, A, Bc, C, c₁, k, ha, hc₁, hk, hbd, -, hgen⟩ :=
    GPhNGIDiffusion.OccupationCLT.dieker_gao_lyapunov M
  have hV0 : ∀ y, 0 ≤ V y := fun y => le_trans (by positivity) (hbd y).1
  have hcoer : ∀ R : ℝ, ∃ r : ℝ, ∀ y, V y ≤ R → ‖y‖ ≤ r := by
    intro R
    refine ⟨Real.sqrt (|R| / a), fun y hy => ?_⟩
    have h1 : ‖y‖ ^ 2 ≤ |R| / a := by
      rw [le_div_iff₀ ha]
      nlinarith [(hbd y).1, le_abs_self R]
    have := Real.abs_le_sqrt h1
    rwa [abs_of_nonneg (norm_nonneg _)] at this
  have hpoly : ∀ y, V y ≤ (|A| + |Bc|) * (1 + ‖y‖ ^ 2) := by
    intro y
    have h1 := (hbd y).2
    have h2 : A * ‖y‖ ^ 2 ≤ |A| * ‖y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)
    nlinarith [le_abs_self Bc, abs_nonneg A, abs_nonneg Bc, sq_nonneg ‖y‖]
  refine ⟨(|A| + |Bc| + k / c₁) / a + 1, by positivity, fun x t => ?_⟩
  obtain ⟨hint, hle⟩ := GPhNGIDiffusion.OccupationCLT.lyapunov_moment_bound M P B X hX V hV hV0
    hcoer 2 (by norm_num) (|A| + |Bc|) hpoly c₁ k hc₁ hk hgen x t
  have hexp : Real.exp (-c₁ * t) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : (0 : ℝ) ≤ t := t.2
    nlinarith)
  have hexp0 : 0 ≤ Real.exp (-c₁ * t) := (Real.exp_pos _).le
  have hEV : ∫ ω, V (X x t ω) ∂P ≤ (|A| + |Bc|) * (1 + ‖x‖ ^ 2) + k / c₁ := by
    have h1 : Real.exp (-c₁ * t) * V x ≤ V x := mul_le_of_le_one_left (hV0 x) hexp
    have h2 : k / c₁ * (1 - Real.exp (-c₁ * t)) ≤ k / c₁ :=
      mul_le_of_le_one_right (by positivity) (by linarith)
    linarith [hpoly x]
  have hpt : ∀ ω, ‖X x t ω‖ₑ ^ 2 ≤ ENNReal.ofReal (V (X x t ω) / a) := by
    intro ω
    rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ ha]
    nlinarith [(hbd (X x t ω)).1]
  calc ∫⁻ ω, ‖X x t ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, ENNReal.ofReal (V (X x t ω) / a) ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal (∫ ω, V (X x t ω) / a ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal (hint.div_const a)
          (Filter.Eventually.of_forall fun ω => div_nonneg (hV0 _) ha.le)).symm
    _ ≤ ENNReal.ofReal (((|A| + |Bc| + k / c₁) / a + 1) * (1 + ‖x‖ ^ 2)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_div]
        have h3 : (|A| + |Bc|) * (1 + ‖x‖ ^ 2) + k / c₁ ≤
            (|A| + |Bc| + k / c₁) * (1 + ‖x‖ ^ 2) := by
          have : 0 ≤ k / c₁ := by positivity
          nlinarith [sq_nonneg ‖x‖]
        have h4 : (∫ ω, V (X x t ω) ∂P) / a ≤ (|A| + |Bc| + k / c₁) * (1 + ‖x‖ ^ 2) / a :=
          div_le_div_of_nonneg_right (hEV.trans h3) ha.le
        calc (∫ ω, V (X x t ω) ∂P) / a ≤ (|A| + |Bc| + k / c₁) * (1 + ‖x‖ ^ 2) / a := h4
          _ = (|A| + |Bc| + k / c₁) / a * (1 + ‖x‖ ^ 2) := by ring
          _ ≤ ((|A| + |Bc| + k / c₁) / a + 1) * (1 + ‖x‖ ^ 2) := by nlinarith [sq_nonneg ‖x‖]
