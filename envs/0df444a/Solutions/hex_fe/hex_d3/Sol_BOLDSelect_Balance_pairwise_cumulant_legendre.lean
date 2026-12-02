-- Prove2me | solution 1 for BOLDSelect.Balance.pairwise_cumulant_legendre
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:14:20.578252+00:00
-- url     : https://prove2.me/submissions/5512dd15-3f58-4006-b84b-e5eb7b9d8090

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

/-- Scaling of a Legendre transform: `sup_γ (γu - α Λ(γ/α)) = α sup_t (tu - Λ t)`. -/
lemma ge2_scale (Λ : ℝ → EReal) (α u : ℝ) (hα : 0 < α) :
    ⨆ γ : ℝ, ((γ * u : ℝ) : EReal) - (α : EReal) * Λ (γ / α) =
      (α : EReal) * ⨆ t : ℝ, ((t * u : ℝ) : EReal) - Λ t := by
  have hα0 : (0 : EReal) ≤ (α : EReal) := by exact_mod_cast hα.le
  have hαt : (α : EReal) ≠ ⊤ := EReal.coe_ne_top α
  have e1 : ∀ γ : ℝ, ((γ * u : ℝ) : EReal) - (α : EReal) * Λ (γ / α) =
      (α : EReal) * (((γ / α * u : ℝ) : EReal) - Λ (γ / α)) := by
    intro γ
    rw [EReal.mul_sub_of_nonneg_of_ne_top hα0 hαt, ← EReal.coe_mul]
    congr 2
    field_simp
  simp_rw [e1]
  set f : ℝ → EReal := fun t => ((t * u : ℝ) : EReal) - Λ t with hf
  have hsurj : Function.Surjective (fun γ : ℝ => γ / α) := fun t => ⟨t * α, by field_simp⟩
  have e2 : ⨆ γ : ℝ, (α : EReal) * f (γ / α) = ⨆ t : ℝ, (α : EReal) * f t :=
    hsurj.iSup_comp (fun t => (α : EReal) * f t)
  simp only [hf] at e2
  rw [e2]
  apply le_antisymm
  · exact iSup_le fun t => mul_le_mul_of_nonneg_left (le_iSup f t) hα0
  · have hinv : ∀ y : EReal, ((α⁻¹ : ℝ) : EReal) * ((α : EReal) * y) = y := by
      intro y
      rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hα.ne', EReal.coe_one, one_mul]
    have hS : ⨆ t, f t ≤ ((α⁻¹ : ℝ) : EReal) * ⨆ t : ℝ, (α : EReal) * f t := by
      refine iSup_le fun t => ?_
      rw [← hinv (f t)]
      exact mul_le_mul_of_nonneg_left (le_iSup (fun t => (α : EReal) * f t) t)
        (by exact_mod_cast (inv_pos.2 hα).le)
    calc (α : EReal) * ⨆ t, f t ≤ (α : EReal) * (((α⁻¹ : ℝ) : EReal) *
          ⨆ t : ℝ, (α : EReal) * f t) := mul_le_mul_of_nonneg_left hS hα0
      _ = ⨆ t : ℝ, (α : EReal) * f t := by
          rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hα.ne', EReal.coe_one, one_mul]

/-- A separable supremum splits. -/
lemma ge2_sep (g₁ g₂ : ℝ → EReal) :
    ⨆ p : ℝ × ℝ, (g₁ p.1 + g₂ p.2) = (⨆ a, g₁ a) + ⨆ b, g₂ b := by
  apply le_antisymm
  · exact iSup_le fun p => add_le_add (le_iSup g₁ p.1) (le_iSup g₂ p.2)
  · refine EReal.add_le_of_forall_lt fun a' ha' b' hb' => ?_
    obtain ⟨a, ha⟩ := lt_iSup_iff.1 ha'
    obtain ⟨b, hb⟩ := lt_iSup_iff.1 hb'
    exact (add_le_add ha.le hb.le).trans (le_iSup (fun p : ℝ × ℝ => g₁ p.1 + g₂ p.2) (a, b))

/-- `c₁ + c₂ - (A + B) = (c₁ - A) + (c₂ - B)` when `A, B > ⊥`. -/
lemma ge2_split (c₁ c₂ : ℝ) (A B : EReal) (hA : A ≠ ⊥) (hB : B ≠ ⊥) :
    ((c₁ + c₂ : ℝ) : EReal) - (A + B) = (((c₁ : ℝ) : EReal) - A) + (((c₂ : ℝ) : EReal) - B) := by
  induction A using EReal.rec with
  | bot => exact absurd rfl hA
  | top => rw [EReal.top_add_of_ne_bot hB, EReal.sub_top, EReal.sub_top, EReal.bot_add]
  | coe a =>
    induction B using EReal.rec with
    | bot => exact absurd rfl hB
    | top => simp [EReal.sub_top]
    | coe b =>
      rw [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add]
      congr 1; ring

lemma ge2_logMGF_ne_bot (F : Measure ℝ) [IsProbabilityMeasure F] (l : ℝ) :
    BellWilliams2001.ThresholdPolicy.logMGF F id l ≠ ⊥ := by
  unfold BellWilliams2001.ThresholdPolicy.logMGF
  rw [Ne, ENNReal.log_eq_bot_iff]
  intro h
  rw [lintegral_eq_zero_iff (by fun_prop)] at h
  have : (fun w : ℝ => ENNReal.ofReal (Real.exp (l * id w))) =ᵐ[F] 0 := h
  have hpos : ∀ w : ℝ, ENNReal.ofReal (Real.exp (l * id w)) ≠ 0 := fun w => by
    simp [Real.exp_pos]
  have := (this.exists)
  obtain ⟨w, hw⟩ := this
  exact hpos w hw

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (x y : Fin M) (θx θy : ℝ)
    (α₁ α₂ : ℝ) (h₁ : 0 < α₁) (h₂ : 0 < α₂) (u₁ u₂ : ℝ) :
    ⨆ γ : ℝ × ℝ, ((γ.1 * u₁ + γ.2 * u₂ : ℝ) : EReal) -
        ((α₁ : EReal) * BellWilliams2001.ThresholdPolicy.logMGF (Fam x θx) id (γ.1 / α₁) +
          (α₂ : EReal) * BellWilliams2001.ThresholdPolicy.logMGF (Fam y θy) id (γ.2 / α₂)) =
      (α₁ : EReal) * rateI Fam x u₁ θx + (α₂ : EReal) * rateI Fam y u₂ θy := by
  set L₁ := BellWilliams2001.ThresholdPolicy.logMGF (Fam x θx) id with hL₁
  set L₂ := BellWilliams2001.ThresholdPolicy.logMGF (Fam y θy) id with hL₂
  have hne : ∀ (α : ℝ), 0 < α → ∀ (L : ℝ → EReal), (∀ t, L t ≠ ⊥) → ∀ t,
      (α : EReal) * L t ≠ ⊥ := by
    intro α hα L hL t
    have := hL t
    induction h : L t using EReal.rec with
    | bot => exact absurd h this
    | top => rw [EReal.coe_mul_top_of_pos hα]; exact top_ne_bot
    | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
  have hb₁ : ∀ t, L₁ t ≠ ⊥ := fun t => by
    have := hFam x θx; exact ge2_logMGF_ne_bot _ t
  have hb₂ : ∀ t, L₂ t ≠ ⊥ := fun t => by
    have := hFam y θy; exact ge2_logMGF_ne_bot _ t
  have e : ∀ γ : ℝ × ℝ, ((γ.1 * u₁ + γ.2 * u₂ : ℝ) : EReal) -
      ((α₁ : EReal) * L₁ (γ.1 / α₁) + (α₂ : EReal) * L₂ (γ.2 / α₂)) =
      ((((γ.1 * u₁ : ℝ) : EReal) - (α₁ : EReal) * L₁ (γ.1 / α₁)) +
        (((γ.2 * u₂ : ℝ) : EReal) - (α₂ : EReal) * L₂ (γ.2 / α₂))) := fun γ =>
    ge2_split _ _ _ _ (hne α₁ h₁ L₁ hb₁ _) (hne α₂ h₂ L₂ hb₂ _)
  simp_rw [e]
  rw [ge2_sep (fun a => ((a * u₁ : ℝ) : EReal) - (α₁ : EReal) * L₁ (a / α₁))
    (fun b => ((b * u₂ : ℝ) : EReal) - (α₂ : EReal) * L₂ (b / α₂)),
    ge2_scale L₁ α₁ u₁ h₁, ge2_scale L₂ α₂ u₂ h₂]
  simp only [rateI, BellWilliams2001.ThresholdPolicy.legendre, hL₁, hL₂]


