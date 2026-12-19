-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_weighted_quadratic_band
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:39:06.629797+00:00
-- url     : https://prove2.me/submissions/e0dc1041-258f-4c71-aeca-314a10655c33

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_5e.hex_71.Thm_PriorAgnosticAgg_RegGen_multiplier_certificate_two
import Theorems.hex_ef.hex_60.Thm_PriorAgnosticAgg_RegGen_ge_diag

universe u

namespace PriorAgnosticAgg

namespace WBand

lemma S_le_one {w a b : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) : Real.sqrt (w * a ^ 2 + (1 - w) * b ^ 2) ≤ 1 := by
  obtain ⟨a0, a1⟩ := ha; obtain ⟨b0, b1⟩ := hb
  rw [Real.sqrt_le_one]
  have : a ^ 2 ≤ 1 := by nlinarith
  have : b ^ 2 ≤ 1 := by nlinarith
  nlinarith

lemma q0 (w a b : ℝ) : w * a ^ 2 + (1 - w) * b ^ 2 =
    1 / 4 - w * (1 - 2 * a) * a - (1 - w) * (1 - 2 * b) * b - w * (a - 1 / 2) ^ 2 - (1 - w) * (b - 1 / 2) ^ 2 := by
  ring

end WBand

/-- **Weighted quadratic band**: for any weight `w ∈ [0,1]`, every measurable aggregator with
`1 - √(w(1-x₁)² + (1-w)(1-x₂)²) ≤ f(x₁,x₂) ≤ √(w x₁² + (1-w) x₂²)` is general-minimax; in particular
the weighted quadratic mean is. -/
theorem RegGen_weighted_quadratic_band_aux (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (∀ f : ℝ → ℝ → ℝ, Measurable (Function.uncurry f) →
      (∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
        1 - Real.sqrt (w * (1 - x₁) ^ 2 + (1 - w) * (1 - x₂) ^ 2) ≤ f x₁ x₂ ∧
        f x₁ x₂ ≤ Real.sqrt (w * x₁ ^ 2 + (1 - w) * x₂ ^ 2)) →
      RegGen.{u} f = ((1 / 4 : ℝ) : EReal)) ∧
    RegGen.{u} (fun x₁ x₂ => Real.sqrt (w * x₁ ^ 2 + (1 - w) * x₂ ^ 2)) = ((1 / 4 : ℝ) : EReal) := by
  have main : ∀ f : ℝ → ℝ → ℝ, Measurable (Function.uncurry f) →
      (∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
        1 - Real.sqrt (w * (1 - x₁) ^ 2 + (1 - w) * (1 - x₂) ^ 2) ≤ f x₁ x₂ ∧
        f x₁ x₂ ≤ Real.sqrt (w * x₁ ^ 2 + (1 - w) * x₂ ^ 2)) →
      RegGen.{u} f = ((1 / 4 : ℝ) : EReal) := by
    intro f hfm hband
    have hf : IsAggFn f := by
      intro a ha b hb
      obtain ⟨l, r⟩ := hband a ha b hb
      have ha' : 1 - a ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
      have hb' : 1 - b ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
      exact ⟨by linarith [WBand.S_le_one hw0 hw1 ha' hb'], r.trans (WBand.S_le_one hw0 hw1 ha hb)⟩
    refine le_antisymm (RegGen_multiplier_certificate_two.{u} f (fun x => w * (1 - 2 * x))
      (fun x => (1 - w) * (1 - 2 * x)) 1 (1 / 4) hf hfm (by fun_prop) (by fun_prop) ?_ ?_ ?_) ?_
    · intro x hx
      rw [abs_le]; constructor <;> nlinarith [hx.1, hx.2]
    · intro x hx
      rw [abs_le]; constructor <;> nlinarith [hx.1, hx.2]
    · intro a ha b hb
      obtain ⟨l, r⟩ := hband a ha b hb
      obtain ⟨f0, f1⟩ := hf a ha b hb
      have hS : 0 ≤ w * a ^ 2 + (1 - w) * b ^ 2 := by
        have := mul_nonneg hw0 (sq_nonneg a); have := mul_nonneg (sub_nonneg.2 hw1) (sq_nonneg b); linarith
      have hS' : 0 ≤ w * (1 - a) ^ 2 + (1 - w) * (1 - b) ^ 2 := by
        have := mul_nonneg hw0 (sq_nonneg (1 - a)); have := mul_nonneg (sub_nonneg.2 hw1) (sq_nonneg (1 - b))
        linarith
      constructor
      · have h1 : f a b ^ 2 ≤ w * a ^ 2 + (1 - w) * b ^ 2 := by
          have := pow_le_pow_left₀ f0 r 2
          rwa [Real.sq_sqrt hS] at this
        have := WBand.q0 w a b
        have : 0 ≤ w * (a - 1 / 2) ^ 2 := mul_nonneg hw0 (sq_nonneg _)
        have : 0 ≤ (1 - w) * (b - 1 / 2) ^ 2 := mul_nonneg (sub_nonneg.2 hw1) (sq_nonneg _)
        nlinarith
      · have h1 : (1 - f a b) ^ 2 ≤ w * (1 - a) ^ 2 + (1 - w) * (1 - b) ^ 2 := by
          have := pow_le_pow_left₀ (by linarith) (show 1 - f a b ≤ Real.sqrt (w * (1 - a) ^ 2 + (1 - w) * (1 - b) ^ 2)
            by linarith) 2
          rwa [Real.sq_sqrt hS'] at this
        have := WBand.q0 w (1 - a) (1 - b)
        have : 0 ≤ w * (1 - a - 1 / 2) ^ 2 := mul_nonneg hw0 (sq_nonneg _)
        have : 0 ≤ (1 - w) * (1 - b - 1 / 2) ^ 2 := mul_nonneg (sub_nonneg.2 hw1) (sq_nonneg _)
        nlinarith
    · have hm : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
      obtain ⟨l, r⟩ := hband _ hm _ hm
      have e1 : w * (1 - 1 / 2 : ℝ) ^ 2 + (1 - w) * (1 - 1 / 2) ^ 2 = (1 / 2) ^ 2 := by ring
      have e2 : w * (1 / 2 : ℝ) ^ 2 + (1 - w) * (1 / 2) ^ 2 = (1 / 2) ^ 2 := by ring
      rw [e1, Real.sqrt_sq (by norm_num)] at l
      rw [e2, Real.sqrt_sq (by norm_num)] at r
      have e : f (1 / 2) (1 / 2) = 1 / 2 := by linarith
      have h := (RegGen_ge_diag.{u} f (1 / 2) ⟨by norm_num, by norm_num⟩).2
      refine le_trans (EReal.coe_le_coe_iff.2 ?_) h
      rw [e]; norm_num
  refine ⟨main, main _ ?_ ?_⟩
  · have : Continuous (Function.uncurry fun x₁ x₂ : ℝ => Real.sqrt (w * x₁ ^ 2 + (1 - w) * x₂ ^ 2)) := by
      unfold Function.uncurry; fun_prop
    exact this.measurable
  · intro x₁ h₁ x₂ h₂
    refine ⟨?_, le_rfl⟩
    -- 1 - √(w(1-a)²+(1-w)(1-b)²) ≤ √(w a²+(1-w) b²)
    have hS : 0 ≤ w * x₁ ^ 2 + (1 - w) * x₂ ^ 2 := by
      have := mul_nonneg hw0 (sq_nonneg x₁); have := mul_nonneg (sub_nonneg.2 hw1) (sq_nonneg x₂); linarith
    have hS' : 0 ≤ w * (1 - x₁) ^ 2 + (1 - w) * (1 - x₂) ^ 2 := by
      have := mul_nonneg hw0 (sq_nonneg (1 - x₁)); have := mul_nonneg (sub_nonneg.2 hw1) (sq_nonneg (1 - x₂))
      linarith
    -- √S ≥ A_w and √S' ≥ 1 - A_w
    have hA : w * x₁ + (1 - w) * x₂ ≤ Real.sqrt (w * x₁ ^ 2 + (1 - w) * x₂ ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      have := mul_nonneg (mul_nonneg hw0 (sub_nonneg.2 hw1)) (sq_nonneg (x₁ - x₂))
      nlinarith
    have hA' : 1 - (w * x₁ + (1 - w) * x₂) ≤ Real.sqrt (w * (1 - x₁) ^ 2 + (1 - w) * (1 - x₂) ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      have := mul_nonneg (mul_nonneg hw0 (sub_nonneg.2 hw1)) (sq_nonneg (x₁ - x₂))
      nlinarith
    linarith

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (∀ f : ℝ → ℝ → ℝ, Measurable (Function.uncurry f) →
      (∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
        1 - Real.sqrt (w * (1 - x₁) ^ 2 + (1 - w) * (1 - x₂) ^ 2) ≤ f x₁ x₂ ∧
        f x₁ x₂ ≤ Real.sqrt (w * x₁ ^ 2 + (1 - w) * x₂ ^ 2)) →
      RegGen.{u} f = ((1 / 4 : ℝ) : EReal)) ∧
    RegGen.{u} (fun x₁ x₂ => Real.sqrt (w * x₁ ^ 2 + (1 - w) * x₂ ^ 2)) = ((1 / 4 : ℝ) : EReal) :=
  RegGen_weighted_quadratic_band_aux.{u} w hw0 hw1
