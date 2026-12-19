-- Prove2me | solution 1 for PriorAgnosticAgg.RegCI_linear_pool_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:01:37.574281+00:00
-- url     : https://prove2.me/submissions/58d83b23-7572-4cc2-aedf-1ef9bb0d2e01

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_13.hex_9a.Thm_PriorAgnosticAgg_binRegret_linear_pool_le
import Theorems.hex_42.hex_e6.Thm_PriorAgnosticAgg_ci_regret_le_of_binRegret_le
import Theorems.hex_af.hex_12.Thm_PriorAgnosticAgg_binRegret_le_Reg_two

universe u

namespace PriorAgnosticAgg

open MeasureTheory

namespace LinPoolReg

lemma pool_isAggFn (w : ℝ) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    IsAggFn (fun x₁ x₂ : ℝ => w * x₁ + (1 - w) * x₂) := by
  intro x₁ hx₁ x₂ hx₂
  obtain ⟨h1, h2⟩ := hx₁; obtain ⟨h3, h4⟩ := hx₂; obtain ⟨h5, h6⟩ := hw
  constructor <;> nlinarith

lemma pool_measurable (w : ℝ) :
    Measurable (Function.uncurry (fun x₁ x₂ : ℝ => w * x₁ + (1 - w) * x₂)) :=
  (measurable_fst.const_mul w).add (measurable_snd.const_mul (1 - w))

lemma inst1 (w : ℝ) :
    binRegret (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) 0 1 (1/2) (1/2) (1/2) 0 1 = w ^ 2 / 4 := by
  unfold binRegret wavg
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
  norm_num
  ring

lemma inst2 (w : ℝ) :
    binRegret (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) 0 1 (1/2) 0 1 (1/2) (1/2) = (1 - w) ^ 2 / 4 := by
  unfold binRegret wavg
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
  norm_num
  ring

lemma Reg_pool_le (w : ℝ) (hw : w ∈ Set.Icc (0:ℝ) 1) (P : Instance.{u} → Prop)
    (hP : ∀ I, P I → I.IsCI) :
    Reg.{u} (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) P ≤ ((max w (1 - w) ^ 2 / 4 : ℝ) : EReal) := by
  refine iSup₂_le fun I hI => EReal.coe_le_coe_iff.2 ?_
  have hθ := I.hθ
  have h1 : max w (1 - w) ^ 2 * (I.θ₂ - I.θ₁) ^ 2 / 4 ≤ max w (1 - w) ^ 2 / 4 := by
    have h0 : 0 ≤ I.θ₂ - I.θ₁ := by linarith [hθ.2.1]
    have h1 : I.θ₂ - I.θ₁ ≤ 1 := by linarith [hθ.1, hθ.2.2]
    have : (I.θ₂ - I.θ₁) ^ 2 ≤ 1 := by nlinarith
    have : 0 ≤ max w (1 - w) ^ 2 := sq_nonneg _
    nlinarith
  refine le_trans (ci_regret_le_of_binRegret_le _ (pool_isAggFn w hw) (pool_measurable w) I
    (hP I hI) _ ?_) h1
  intro u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂
  exact binRegret_linear_pool_le _ _ _ _ _ _ _ w ⟨measureReal_nonneg, measureReal_le_one⟩
    hu₁ hv₁ hu₂ hv₂ hw

lemma Reg_pool_ge (w : ℝ) (P : Instance.{u} → Prop)
    (hP : ∀ I : Instance.{u}, (I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1 ∧ I.TwoSignals) → P I) :
    ((max w (1 - w) ^ 2 / 4 : ℝ) : EReal) ≤ Reg.{u} (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) P := by
  have mono : Reg.{u} (fun x₁ x₂ => w * x₁ + (1 - w) * x₂)
      (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1 ∧ I.TwoSignals)
      ≤ Reg.{u} (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) P := by
    unfold Reg
    exact iSup₂_le fun I hI => le_iSup₂ (f := fun (J : Instance.{u}) (_ : P J) =>
      ((regret (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) J : ℝ) : EReal)) I (hP I hI)
  refine le_trans ?_ mono
  have hh : (1/2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  rcases le_total (1 - w) w with h | h
  · rw [max_eq_left h]
    have := binRegret_le_Reg_two.{u} (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) 0 1
      ⟨le_refl _, zero_le_one, le_refl _⟩ (1/2) (1/2) (1/2) 0 1 hh hh hh h0 h1
    rwa [inst1] at this
  · rw [max_eq_right h]
    have := binRegret_le_Reg_two.{u} (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) 0 1
      ⟨le_refl _, zero_le_one, le_refl _⟩ (1/2) 0 1 (1/2) (1/2) hh h0 h1 hh hh
    rwa [inst2] at this

end LinPoolReg

/-- **Linear opinion pools: worst-case regret `max(w, 1 - w)² / 4`.** -/
theorem RegCI_linear_pool_eq (w : ℝ) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    RegCI.{u} (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) = ((max w (1 - w) ^ 2 / 4 : ℝ) : EReal) ∧
    Reg.{u} (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1)
      = ((max w (1 - w) ^ 2 / 4 : ℝ) : EReal) :=
  ⟨le_antisymm (LinPoolReg.Reg_pool_le w hw _ fun _ h => h) (LinPoolReg.Reg_pool_ge w _ fun _ h => h.1),
   le_antisymm (LinPoolReg.Reg_pool_le w hw _ fun _ h => h.1)
     (LinPoolReg.Reg_pool_ge w _ fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)⟩

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (w : ℝ) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    RegCI.{u} (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) = ((max w (1 - w) ^ 2 / 4 : ℝ) : EReal) ∧
    Reg.{u} (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1)
      = ((max w (1 - w) ^ 2 / 4 : ℝ) : EReal) :=
  PriorAgnosticAgg.RegCI_linear_pool_eq w hw
