-- Prove2me | solution 1 for PriorAgnosticAgg.Reg01_weighted_band_power_mean
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:47:09.806305+00:00
-- url     : https://prove2.me/submissions/0526331c-1a82-4995-85a5-34b419afdf51

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_ef.hex_60.Thm_PriorAgnosticAgg_RegGen_ge_diag
import Theorems.hex_b4.hex_32.Thm_PriorAgnosticAgg_RegGen_weighted_quartic_band
import Theorems.hex_12.hex_8d.Thm_PriorAgnosticAgg_RegGen_weighted_power_mean

universe u
namespace PriorAgnosticAgg

namespace R01W

lemma reg01_le_gen (f : ℝ → ℝ → ℝ) :
    Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ≤ RegGen.{u} f := by
  unfold RegGen Reg
  exact iSup_mono fun I => iSup_le fun _ => le_iSup (fun _ : True => ((regret f I : ℝ) : EReal)) trivial

lemma reg01_ge (f : ℝ → ℝ → ℝ) :
    ((1 / 4 : ℝ) : EReal) ≤ Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) := by
  refine le_trans ?_ (RegGen_ge_diag.{u} f (1 / 2) ⟨by norm_num, by norm_num⟩).1
  rw [EReal.coe_le_coe_iff]
  nlinarith [sq_nonneg (f (1 / 2) (1 / 2) - 1 / 2)]

lemma of_gen (f : ℝ → ℝ → ℝ) (h : RegGen.{u} f = ((1 / 4 : ℝ) : EReal)) :
    Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) :=
  le_antisymm ((reg01_le_gen.{u} f).trans h.le) (reg01_ge.{u} f)

end R01W

theorem Reg01_weighted_band_power_mean_aux (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (∀ f : ℝ → ℝ → ℝ, Measurable (Function.uncurry f) →
      (∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
        1 - Real.sqrt (w * (1 - x₁) ^ 2 + (1 - w) * (1 - x₂) ^ 2) ≤ f x₁ x₂ ∧
        f x₁ x₂ ≤ Real.sqrt (Real.sqrt (w * x₁ ^ 4 + (1 - w) * x₂ ^ 4))) →
      Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal)) ∧
    (∀ p : ℝ, 1 ≤ p → p ≤ 4 →
      Reg.{u} (fun x₁ x₂ => (w * x₁ ^ p + (1 - w) * x₂ ^ p) ^ (1 / p))
        (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal)) := by
  refine ⟨fun f hfm hb => R01W.of_gen.{u} f ((RegGen_weighted_quartic_band.{u} w hw0 hw1).1 f hfm hb),
    fun p hp1 hp4 => R01W.of_gen.{u} _ (RegGen_weighted_power_mean.{u} w p hw0 hw1 hp1 hp4)⟩

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (∀ f : ℝ → ℝ → ℝ, Measurable (Function.uncurry f) →
      (∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
        1 - Real.sqrt (w * (1 - x₁) ^ 2 + (1 - w) * (1 - x₂) ^ 2) ≤ f x₁ x₂ ∧
        f x₁ x₂ ≤ Real.sqrt (Real.sqrt (w * x₁ ^ 4 + (1 - w) * x₂ ^ 4))) →
      Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal)) ∧
    (∀ p : ℝ, 1 ≤ p → p ≤ 4 →
      Reg.{u} (fun x₁ x₂ => (w * x₁ ^ p + (1 - w) * x₂ ^ p) ^ (1 / p))
        (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal)) :=
  Reg01_weighted_band_power_mean_aux.{u} w hw0 hw1
