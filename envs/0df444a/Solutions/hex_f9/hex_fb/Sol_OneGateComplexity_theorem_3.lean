-- Prove2me | solution 1 for OneGateComplexity.theorem_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:31:53.281013+00:00
-- url     : https://prove2.me/submissions/28aa07bc-1b66-46e2-ace4-3de24c7478d1
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_17.hex_39.Def_OneGateComplexity_Circuits
import Theorems.hex_5a.hex_87.Thm_OneGateComplexity_proposition_8
import Theorems.hex_79.hex_8f.Thm_OneGateComplexity_proposition_9

open Matrix MeasureTheory
open scoped ENNReal

open OneGateComplexity

namespace OneGateComplexity.Aux3

theorem circuitLaw_finite (n T : ℕ) : IsFiniteMeasure (circuitLaw n T) := by
  have : IsFiniteMeasure (oneGateLaw n) := by unfold oneGateLaw; infer_instance
  constructor
  unfold circuitLaw
  rw [Measure.pi_univ]
  exact ENNReal.prod_lt_top (fun i _ => measure_lt_top _ _)

/-- Monotonicity of the event in the threshold. -/
theorem event_mono (n T : ℕ) (x y : ℝ) (hxy : x ≤ y) :
    (circuitLaw n T).real {ω | (complexity (1 / 2) (circuitU ω) : ℝ≥0∞) ≤ ENNReal.ofReal x} ≤
      (circuitLaw n T).real {ω | (complexity (1 / 2) (circuitU ω) : ℝ≥0∞) ≤ ENNReal.ofReal y} := by
  have := circuitLaw_finite n T
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  exact hω.trans (ENNReal.ofReal_le_ofReal hxy)

/-- `n ≥ 1` whenever `2 ≤ T ≤ D`. -/
theorem n_pos (n T : ℕ) (hT : 2 ≤ T) (hTD : T ≤ Ddim n) : 1 ≤ n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp [Ddim] at hTD
    omega
  · exact h

/-- `(T/n²)(1 + log(D/T)) ≤ T (1 + log 4)`. -/
theorem exponent_le (n T : ℕ) (hT : 2 ≤ T) (hTD : T ≤ Ddim n) :
    (T : ℝ) / (n : ℝ) ^ 2 * (1 + Real.log ((Ddim n : ℝ) / T)) ≤ T * (1 + Real.log 4) := by
  have hn := n_pos n T hT hTD
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTD' : (T : ℝ) ≤ Ddim n := by exact_mod_cast hTD
  have hD4 : (Ddim n : ℝ) ≤ 4 ^ n := by
    unfold Ddim
    have : 4 ^ n - 1 ≤ 4 ^ n := Nat.sub_le _ _
    exact_mod_cast this
  have hlog : Real.log ((Ddim n : ℝ) / T) ≤ n * Real.log 4 := by
    have h1 : (Ddim n : ℝ) / T ≤ 4 ^ n := by
      rw [div_le_iff₀ (by linarith)]
      have h4 : (0 : ℝ) < 4 ^ n := by positivity
      nlinarith
    have h2 : 0 < (Ddim n : ℝ) / T := div_pos (by linarith) (by linarith)
    calc Real.log ((Ddim n : ℝ) / T) ≤ Real.log (4 ^ n) := Real.log_le_log h2 h1
      _ = n * Real.log 4 := by rw [Real.log_pow]
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h3 : 1 + Real.log ((Ddim n : ℝ) / T) ≤ (n : ℝ) ^ 2 * (1 + Real.log 4) := by
    have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h1n : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have : (n : ℝ) * Real.log 4 ≤ (n : ℝ) ^ 2 * Real.log 4 :=
      mul_le_mul_of_nonneg_right hnn hlog4
    nlinarith
  have hn2 : 0 < (n : ℝ) ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hn2]
  nlinarith

end OneGateComplexity.Aux3

open OneGateComplexity.Aux3 in
theorem solution :
    (∃ c : ℝ, 0 < c ∧ ∃ a : ℝ, 0 < a ∧ ∀ n T : ℕ, 2 ≤ T → T ≤ Ddim n →
      (circuitLaw n T).real
          {ω | (complexity (1 / 2) (circuitU ω) : ℝ≥0∞) ≤ ENNReal.ofReal (c * T / Real.log T)} ≤
        Real.exp (-(a * ((T : ℝ) / (n : ℝ) ^ 2 * (1 + Real.log ((Ddim n : ℝ) / T)))))) ∧
    (∀ C₁ : ℝ, 0 < C₁ → ∃ c' : ℝ, 0 < c' ∧ ∃ a' : ℝ, 0 < a' ∧ ∀ n T : ℕ, 2 ≤ T → T ≤ Ddim n →
      (T : ℝ) ≤ C₁ * (n : ℝ) ^ 2 →
        (circuitLaw n T).real
            {ω | (complexity (1 / 2) (circuitU ω) : ℝ≥0∞) ≤ ENNReal.ofReal (c' * T / Real.log T)} ≤
          Real.exp (-(a' * T))) := by
  obtain ⟨c₀, hc₀, c₉, hc₉, a₉, ha₉, h9⟩ := OneGateComplexity.proposition_9
  obtain ⟨h8a, h8b⟩ := OneGateComplexity.proposition_8
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : 0 < 1 + Real.log 4 := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  -- small `T`: the event for `c T / log T` is contained in the event for `c₉ T`
  have small : ∀ (c : ℝ), 0 < c → c ≤ c₉ * Real.log 2 → ∀ n T : ℕ, 2 ≤ T →
      (circuitLaw n T).real
          {ω | (complexity (1 / 2) (circuitU ω) : ℝ≥0∞) ≤ ENNReal.ofReal (c * T / Real.log T)} ≤
        (circuitLaw n T).real
          {ω | (complexity (1 / 2) (circuitU ω) : ℝ≥0∞) ≤ ENNReal.ofReal (c₉ * T)} := by
    intro c hc hcc n T hT
    apply event_mono
    have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
    have hlT : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT'
    have hlTpos : 0 < Real.log T := lt_of_lt_of_le hlog2 hlT
    rw [div_le_iff₀ hlTpos]
    have : c ≤ c₉ * Real.log T := hcc.trans (by nlinarith)
    nlinarith
  refine ⟨?_, ?_⟩
  · obtain ⟨c₈, hc₈, a₈, ha₈, h8⟩ := h8a c₀ hc₀
    refine ⟨min c₈ (c₉ * Real.log 2), lt_min hc₈ (by positivity),
      min a₈ (a₉ / (1 + Real.log 4)), lt_min ha₈ (by positivity), ?_⟩
    intro n T hT hTD
    rcases le_or_gt (c₀ * n) (T : ℝ) with hbig | hsmall
    · calc _ ≤ (circuitLaw n T).real
            {ω | (complexity (1 / 2) (circuitU ω) : ℝ≥0∞) ≤ ENNReal.ofReal (c₈ * T / Real.log T)} := by
            apply event_mono
            have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
            have hlTpos : 0 < Real.log T := Real.log_pos (by linarith)
            apply div_le_div_of_nonneg_right _ hlTpos.le
            exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ ≤ Real.exp (-(a₈ * ((T : ℝ) / (n : ℝ) ^ 2 * (1 + Real.log ((Ddim n : ℝ) / T))))) :=
            h8 n T hT hbig hTD
        _ ≤ _ := by
            apply Real.exp_le_exp.mpr
            apply neg_le_neg
            have hX := exponent_le n T hT hTD
            set X := (T : ℝ) / (n : ℝ) ^ 2 * (1 + Real.log ((Ddim n : ℝ) / T))
            have hX0 : 0 ≤ X := by
              have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
              have hTD' : (T : ℝ) ≤ Ddim n := by exact_mod_cast hTD
              have h1 : 1 ≤ (Ddim n : ℝ) / T := by
                rw [le_div_iff₀ (by linarith)]
                linarith
              have h2 := Real.log_nonneg h1
              apply mul_nonneg (by positivity)
              linarith
            exact mul_le_mul_of_nonneg_right (min_le_left _ _) hX0
    · calc _ ≤ (circuitLaw n T).real
            {ω | (complexity (1 / 2) (circuitU ω) : ℝ≥0∞) ≤ ENNReal.ofReal (c₉ * T)} :=
            small _ (lt_min hc₈ (by positivity)) (min_le_right _ _) n T hT
        _ ≤ Real.exp (-(a₉ * T)) := h9 n T hT hsmall.le
        _ ≤ _ := by
            apply Real.exp_le_exp.mpr
            apply neg_le_neg
            have hX := exponent_le n T hT hTD
            set X := (T : ℝ) / (n : ℝ) ^ 2 * (1 + Real.log ((Ddim n : ℝ) / T))
            have hT0 : (0 : ℝ) ≤ T := by positivity
            have hm : min a₈ (a₉ / (1 + Real.log 4)) ≤ a₉ / (1 + Real.log 4) := min_le_right _ _
            have hm0 : 0 ≤ min a₈ (a₉ / (1 + Real.log 4)) := le_of_lt (lt_min ha₈ (by positivity))
            calc min a₈ (a₉ / (1 + Real.log 4)) * X
                ≤ min a₈ (a₉ / (1 + Real.log 4)) * (T * (1 + Real.log 4)) :=
                  mul_le_mul_of_nonneg_left hX hm0
              _ ≤ a₉ / (1 + Real.log 4) * (T * (1 + Real.log 4)) :=
                  mul_le_mul_of_nonneg_right hm (by positivity)
              _ = a₉ * T := by field_simp
  · intro C₁ hC₁
    obtain ⟨c₈, hc₈, a₈, ha₈, h8⟩ := h8b c₀ hc₀ C₁ hC₁
    refine ⟨min c₈ (c₉ * Real.log 2), lt_min hc₈ (by positivity), min a₈ a₉, lt_min ha₈ ha₉, ?_⟩
    intro n T hT hTD hTC
    rcases le_or_gt (c₀ * n) (T : ℝ) with hbig | hsmall
    · calc _ ≤ (circuitLaw n T).real
            {ω | (complexity (1 / 2) (circuitU ω) : ℝ≥0∞) ≤ ENNReal.ofReal (c₈ * T / Real.log T)} := by
            apply event_mono
            have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
            have hlTpos : 0 < Real.log T := Real.log_pos (by linarith)
            apply div_le_div_of_nonneg_right _ hlTpos.le
            exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ ≤ Real.exp (-(a₈ * T)) := h8 n T hT hbig hTD hTC
        _ ≤ _ := by
            apply Real.exp_le_exp.mpr
            apply neg_le_neg
            exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    · calc _ ≤ (circuitLaw n T).real
            {ω | (complexity (1 / 2) (circuitU ω) : ℝ≥0∞) ≤ ENNReal.ofReal (c₉ * T)} :=
            small _ (lt_min hc₈ (by positivity)) (min_le_right _ _) n T hT
        _ ≤ Real.exp (-(a₉ * T)) := h9 n T hT hsmall.le
        _ ≤ _ := by
            apply Real.exp_le_exp.mpr
            apply neg_le_neg
            exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
