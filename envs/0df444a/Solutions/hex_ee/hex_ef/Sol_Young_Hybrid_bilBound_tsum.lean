-- Prove2me | solution 1 for Young.Hybrid.bilBound_tsum
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:23:49.496483+00:00
-- url     : https://prove2.me/submissions/c16b62ed-9584-4fb8-b3bc-ea5d8b3dd096

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Theorems.hex_94.hex_c0.Thm_Young_Hybrid_BetaOK_integrable
import Theorems.hex_d9.hex_2e.Thm_Young_Hybrid_integrable_outer_pair
import Theorems.hex_0e.hex_cb.Thm_Young_Hybrid_integrable_pair
import Mathlib

/-!
# A calculus of bilinear bounds (Theorem 1.5, stage E2)

For finite index sets `J₁, J₂` and a kernel `K(j₁, t₁, j₂, t₂)`, `BilBound J₁ J₂ S₁ S₂ K B` says
`|Σ_{j₁, j₂} ∫∫ \bar β₁(j₁, t₁) β₂(j₂, t₂) K(j₁, t₁, j₂, t₂)| ≤ B ‖β₁‖ ‖β₂‖` for all continuous,
compactly supported `β₁, β₂`. The error terms of the functional-equation side are built from a base
kernel `Σ_c f(c) \bar Λ₁ Λ₂` (bounded by the large sieve, `bilBound_base`) by multiplying with side
factors (`bilBound_side`), finite sums, sums over `d` (`bilBound_tsum`) and integrals
(`bilBound_integral`).
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid

variable {ι ι₁ ι₂ : Type*}

























variable {J₁ : Finset ι₁} {J₂ : Finset ι₂} {S₁ S₂ : Set ℝ}















































end Young.Hybrid



open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {ι ι₁ ι₂ : Type*}
variable {J₁ : Finset ι₁} {J₂ : Finset ι₂} {S₁ S₂ : Set ℝ}

/-- **Sum layer**: a kernel `K = Σ'_d K_d` with `BilBound (K_d) (B d)`. -/
theorem solution {α : Type*} [Countable α] (Kd : α → ι₁ → ℝ → ι₂ → ℝ → ℂ)
    {K : ι₁ → ℝ → ι₂ → ℝ → ℂ} (hK : ∀ j₁ t₁ j₂ t₂, K j₁ t₁ j₂ t₂ = ∑' d, Kd d j₁ t₁ j₂ t₂)
    (hc : ∀ d, KCont (Kd d)) {G : α → ℝ} (hG : Summable G)
    (hb : ∀ d j₁ t₁ j₂ t₂, ‖Kd d j₁ t₁ j₂ t₂‖ ≤ G d) {B : α → ℝ} (hB : Summable B)
    (h : ∀ d, BilBound J₁ J₂ S₁ S₂ (Kd d) (B d)) : BilBound J₁ J₂ S₁ S₂ K (∑' d, B d) := by
  intro β₁ β₂ h₁' h₂'
  have h₁ := h₁'.1
  have h₂ := h₂'.1
  set I₁ : ι₁ → ℝ := fun j ↦ ∫ t, ‖β₁ j t‖
  set I₂ : ι₂ → ℝ := fun j ↦ ∫ t, ‖β₂ j t‖
  have hI₁ : ∀ j, 0 ≤ I₁ j := fun j ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have hI₂ : ∀ j, 0 ≤ I₂ j := fun j ↦ integral_nonneg fun _ ↦ norm_nonneg _
  -- the inner integrals
  have nin : ∀ d j₁ j₂ t₁, ‖∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ * Kd d j₁ t₁ j₂ t₂‖ ≤
      ‖β₁ j₁ t₁‖ * G d * I₂ j₂ := by
    intro d j₁ j₂ t₁
    have hi : Integrable fun t₂ ↦ ‖β₁ j₁ t₁‖ * G d * ‖β₂ j₂ t₂‖ :=
      (h₂.integrable j₂).norm.const_mul _
    refine (norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall fun t₂ ↦ ?_)).trans ?_
    · rw [norm_mul, norm_mul, Complex.norm_conj]
      have := hb d j₁ t₁ j₂ t₂
      calc ‖β₁ j₁ t₁‖ * ‖β₂ j₂ t₂‖ * ‖Kd d j₁ t₁ j₂ t₂‖ ≤ ‖β₁ j₁ t₁‖ * ‖β₂ j₂ t₂‖ * G d := by
            gcongr
        _ = _ := by ring
    · rw [integral_const_mul]
  have nout : ∀ d j₁ j₂, ‖∫ t₁, ∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ * Kd d j₁ t₁ j₂ t₂‖ ≤
      G d * (I₁ j₁ * I₂ j₂) := by
    intro d j₁ j₂
    have hi : Integrable fun t₁ ↦ ‖β₁ j₁ t₁‖ * G d * I₂ j₂ :=
      ((h₁.integrable j₁).norm.mul_const _).mul_const _
    refine (norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall fun t₁ ↦ nin d j₁ j₂ t₁)).trans
      (le_of_eq ?_)
    rw [integral_mul_const, integral_mul_const]; ring
  have e : bilForm J₁ J₂ K β₁ β₂ = ∑' d, bilForm J₁ J₂ (Kd d) β₁ β₂ := by
    unfold bilForm
    have step : ∀ j₁ j₂, ∫ t₁, ∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ * K j₁ t₁ j₂ t₂ =
        ∑' d, ∫ t₁, ∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ * Kd d j₁ t₁ j₂ t₂ := by
      intro j₁ j₂
      have inner : ∀ t₁, ∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ * K j₁ t₁ j₂ t₂ =
          ∑' d, ∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ * Kd d j₁ t₁ j₂ t₂ := by
        intro t₁
        rw [integral_tsum_of_summable_integral_norm]
        · refine integral_congr_ae (Filter.Eventually.of_forall fun t₂ ↦ ?_)
          simp only [hK]; rw [tsum_mul_left]
        · exact fun d ↦ integrable_pair h₁ h₂ j₁ j₂ t₁
            ((hc d j₁ j₂).comp (continuous_const.prodMk continuous_id))
        · refine Summable.of_nonneg_of_le (fun d ↦ integral_nonneg fun _ ↦ norm_nonneg _)
            (fun d ↦ ?_) ((hG.mul_left ‖β₁ j₁ t₁‖).mul_right (I₂ j₂))
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((h₂.integrable j₂).norm.const_mul (‖β₁ j₁ t₁‖ * G d))
            (Filter.Eventually.of_forall fun t₂ ↦ ?_) |>.trans (le_of_eq ?_)
          · simp only [norm_mul, Complex.norm_conj]
            have := hb d j₁ t₁ j₂ t₂
            calc ‖β₁ j₁ t₁‖ * ‖β₂ j₂ t₂‖ * ‖Kd d j₁ t₁ j₂ t₂‖ ≤ ‖β₁ j₁ t₁‖ * ‖β₂ j₂ t₂‖ * G d := by
                  gcongr
              _ = _ := by ring
          · rw [integral_const_mul]
      simp_rw [inner]
      rw [integral_tsum_of_summable_integral_norm]
      · exact fun d ↦ integrable_outer_pair h₁ h₂ (hc d) j₁ j₂
      · refine Summable.of_nonneg_of_le (fun d ↦ integral_nonneg fun _ ↦ norm_nonneg _)
          (fun d ↦ ?_) ((hG.mul_left (I₁ j₁)).mul_right (I₂ j₂))
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (((h₁.integrable j₁).norm.mul_const (G d)).mul_const (I₂ j₂))
          (Filter.Eventually.of_forall fun t₁ ↦ nin d j₁ j₂ t₁) |>.trans (le_of_eq ?_)
        rw [integral_mul_const, integral_mul_const]
    simp_rw [step]
    have hsum : ∀ j₁ j₂, Summable fun d ↦
        ∫ t₁, ∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ * Kd d j₁ t₁ j₂ t₂ := fun j₁ j₂ ↦
      Summable.of_norm_bounded (hG.mul_right (I₁ j₁ * I₂ j₂)) fun d ↦ nout d j₁ j₂
    rw [sum_congr rfl fun j₁ _ ↦ (Summable.tsum_finsetSum fun j₂ _ ↦ hsum j₁ j₂).symm]
    exact (Summable.tsum_finsetSum fun j₁ _ ↦ summable_sum fun j₂ _ ↦ hsum j₁ j₂).symm
  rw [e]
  have := tsum_of_norm_bounded (hB.mul_right (bnrm J₁ β₁ * bnrm J₂ β₂)).hasSum fun d ↦ by
    rw [← mul_assoc]; exact h d β₁ β₂ h₁' h₂'
  rw [tsum_mul_right, ← mul_assoc] at this
  exact this
