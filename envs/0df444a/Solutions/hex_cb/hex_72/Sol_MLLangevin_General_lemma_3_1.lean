-- Prove2me | solution 1 for MLLangevin.General.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T05:53:00.955148+00:00
-- url     : https://prove2.me/submissions/c134c095-f484-4342-bfbc-d5364fa03d10

import Mathlib
import Definitions.hex_2c.hex_de.Def_MLLangevin_General_Setting

namespace MLLangevin.General

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

lemma integral_exp_neg_le (α τ T : ℝ) (hα : 0 < α) (_hτT : τ ≤ T) :
    ∫ s in τ..T, Real.exp (-α * s) ≤ Real.exp (-α * τ) / α := by
  have hderiv : ∀ x ∈ Set.uIcc τ T,
      HasDerivAt (fun s => -Real.exp (-α * s) / α) (Real.exp (-α * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun s => -α * s) (-α) x := by
      simpa using (hasDerivAt_id x).const_mul (-α)
    have h2 : HasDerivAt (fun s => -Real.exp (-α * s) / α) (-(Real.exp (-α * x) * -α) / α) x :=
      (h1.exp.neg).div_const α
    exact h2.congr_deriv (by field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have : 0 ≤ Real.exp (-α * T) / α := div_nonneg (Real.exp_pos _).le hα.le
  have e : -Real.exp (-α * T) / α - -Real.exp (-α * τ) / α
      = Real.exp (-α * τ) / α - Real.exp (-α * T) / α := by ring
  linarith

end MLLangevin.General

open MLLangevin.General MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem solution {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℝ≥0 → Ω → Rd d) (hW : EthierKurtz.IsStandardBrownian P W)
    (b : Rd d → Rd d) (σ : Rd d → (Rd d →L[ℝ] Rd d))
    (hb : ∃ K, LipschitzWith K b) (hσ : ∃ K, LipschitzWith K σ)
    (f : Rd d → ℝ) (hf : ∃ K, LipschitzWith K f) (πγ : ℝ → Measure (Rd d))
    (α η₀ : ℝ) (c₁ : Rd d → ℝ) (hα : 0 < α) (hH1 : H1 P b σ W f πγ α η₀ c₁)
    (γ : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) η₀) (m : ℕ) (hm : m = 1 ∨ m = 2)
    (τ T : ℝ) (hτ : 0 < τ) (hT : 0 < T) (hτT : τ ≤ T / 2) (x : Rd d) :
    |(T - τ)⁻¹ * ∫ s in τ..T,
        (∫ ω, f (eulerChain b σ γ x W (m * ⌊s / ((m : ℝ) * γ)⌋₊) ω) ∂P - ∫ y, f y ∂(πγ γ))|
      ≤ 2 * Real.exp (α * ((m : ℝ) * γ)) * c₁ x * lipConst f * Real.exp (-α * τ) / (α * T) := by
  set η : ℝ := (m : ℝ) * γ with hη
  have hm0 : (0 : ℝ) < m := by rcases hm with h | h <;> simp [h]
  have hηpos : 0 < η := mul_pos hm0 hγ.1
  set K : ℝ := c₁ x * lipConst f with hK
  set g : ℝ → ℝ := fun s =>
    ∫ ω, f (eulerChain b σ γ x W (m * ⌊s / η⌋₊) ω) ∂P - ∫ y, f y ∂(πγ γ) with hg
  have hbound : ∀ s, |g s| ≤ K * Real.exp (-α * (η * ⌊s / η⌋₊)) := by
    intro s
    have := hH1 x γ hγ (m * ⌊s / η⌋₊)
    simp only [hg, hK]
    convert this using 3
    push_cast; ring
  have hK0 : 0 ≤ K := by
    have h := hbound 0
    have h' : 0 ≤ K * Real.exp (-α * (η * ⌊(0:ℝ) / η⌋₊)) := (abs_nonneg _).trans h
    exact nonneg_of_mul_nonneg_left h' (Real.exp_pos _)
  have hbound2 : ∀ s, |g s| ≤ K * Real.exp (α * η) * Real.exp (-α * s) := by
    intro s
    refine (hbound s).trans ?_
    have e : K * Real.exp (α * η) * Real.exp (-α * s) = K * Real.exp (α * η + -α * s) := by
      rw [Real.exp_add]; ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ hK0
    apply Real.exp_le_exp.mpr
    have h1 : s / η < ⌊s / η⌋₊ + 1 := Nat.lt_floor_add_one _
    have h2 : s < η * ⌊s / η⌋₊ + η := by
      have := mul_lt_mul_of_pos_left h1 hηpos
      rw [mul_div_cancel₀ _ hηpos.ne'] at this
      linarith
    nlinarith
  have hτT' : τ ≤ T := by linarith
  have hint : |∫ s in τ..T, g s| ≤ K * Real.exp (α * η) * (Real.exp (-α * τ) / α) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) (f := g)
      (g := fun s => K * Real.exp (α * η) * Real.exp (-α * s)) hτT'
      (Filter.Eventually.of_forall (fun s _ => by simpa [Real.norm_eq_abs] using hbound2 s))
      (by apply Continuous.intervalIntegrable; fun_prop)
    rw [Real.norm_eq_abs] at h
    refine h.trans ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_exp_neg_le α τ T hα hτT')
      (mul_nonneg hK0 (Real.exp_pos _).le)
  have hTτ : 0 < T - τ := by linarith
  have hinv : (T - τ)⁻¹ ≤ 2 / T := by
    rw [inv_eq_one_div, div_le_div_iff₀ hTτ hT]; linarith
  rw [abs_mul, abs_of_pos (inv_pos.mpr hTτ)]
  calc (T - τ)⁻¹ * |∫ s in τ..T, g s|
      ≤ (2 / T) * (K * Real.exp (α * η) * (Real.exp (-α * τ) / α)) :=
        mul_le_mul hinv hint (abs_nonneg _) (by positivity)
    _ = 2 * Real.exp (α * η) * K * Real.exp (-α * τ) / (α * T) := by
        field_simp
    _ = _ := by simp only [hK]; ring
