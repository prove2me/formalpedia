-- Prove2me | solution 1 for ConsumerMenuComplexity.Independent.lagrangian_structured_formula
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:00:02.278263+00:00
-- url     : https://prove2.me/submissions/cbb4ef5d-9b46-4eeb-906e-b76536e030c8

import Mathlib
import Definitions.hex_cf.hex_58.Def_ConsumerMenuComplexity_Independent_Basics
import Theorems.hex_33.hex_fc.Thm_ConsumerMenuComplexity_Independent_supply_item_two_uniform
import Theorems.hex_96.hex_89.Thm_ConsumerMenuComplexity_Independent_supply_item_one_density
import Theorems.hex_71.hex_9f.Thm_ConsumerMenuComplexity_Independent_expectedUtility_finite
open MeasureTheory
open scoped NNReal ENNReal

namespace ConsumerMenuComplexity.Independent
namespace Eq12Aux
open Basics

lemma integrableOn_of_densityLaw (f : ℝ → ℝ) (hf : IsDensity f) (g : ℝ≥0 → ℝ)
    (hg : Measurable g) (hint : Integrable g (densityLaw f)) :
    IntegrableOn (fun t => f t * g t.toNNReal) (Set.Ioi 0) := by
  unfold densityLaw at hint
  rw [integrable_map_measure hg.aestronglyMeasurable measurable_real_toNNReal.aemeasurable] at hint
  rw [integrable_withDensity_iff_integrable_smul' hf.1.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))] at hint
  apply Integrable.integrableOn
  refine hint.congr (Filter.Eventually.of_forall (fun t => ?_))
  simp [ENNReal.toReal_ofReal (hf.2.1 t)]

lemma integrable_uniform_id : Integrable (fun v : ℝ≥0 => (v : ℝ)) uniformLaw := by
  unfold uniformLaw
  rw [integrable_map_measure (by fun_prop) measurable_real_toNNReal.aemeasurable]
  have : IntegrableOn (fun t : ℝ => ((t.toNNReal : ℝ≥0) : ℝ)) (Set.Icc 0 1) :=
    (by fun_prop : Continuous (fun t : ℝ => ((t.toNNReal : ℝ≥0) : ℝ))).integrableOn_Icc
  exact this.mono_set Set.Ioo_subset_Icc_self

lemma setIntegral_Ioo_mul_id (d : ℝ) : ∫ w in Set.Ioo (0:ℝ) 1, d * w = d / 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_const_mul, integral_id]; ring

lemma integrableOn_Ioo_cont {g : ℝ → ℝ} (hg : Continuous g) :
    IntegrableOn g (Set.Ioo (0:ℝ) 1) :=
  hg.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

lemma max_sub_self (a b : ℝ) : max a b - b = max (a - b) 0 := by
  simp only [max_def]; split_ifs <;> linarith

lemma max_sub_left (u d : ℝ) : max u d - u = d - min d u := by
  simp only [max_def, min_def]; split_ifs <;> linarith

end Eq12Aux
end ConsumerMenuComplexity.Independent

open ConsumerMenuComplexity.Independent ConsumerMenuComplexity.Independent.Basics
  ConsumerMenuComplexity.Independent.Eq12Aux

theorem solution (f : ℝ → ℝ) (hf : IsDensity f) (hF1 : F1 f) (hF2 : F2 f)
    (c d : ℝ) (S : Set ConsumerMenuComplexity.Independent.Option) (M : Mechanism)
    (hS : ValidMenu S) (hM : Admissible M)
    (hchoice : Selects S M) (hstructured : Structured S d) :
    IntegrableOn (fun t : ℝ => (f t + deriv f t) *
        (∫ w in Set.Ioo (0:ℝ) 1, max (utility M (typeAt t.toNNReal 0) - d * w) 0) +
        c * f t * min d (utility M (typeAt t.toNNReal 0))) (Set.Ioi 0) ∧
    lagrangian (productLaw (densityLaw f) uniformLaw) ![1, c] M =
      ((d * (1 / 2 - c) + ∫ t in Set.Ioi (0:ℝ), ((f t + deriv f t) *
        (∫ w in Set.Ioo (0:ℝ) 1, max (utility M (typeAt t.toNNReal 0) - d * w) 0) +
        c * f t * min d (utility M (typeAt t.toNNReal 0))) : ℝ) : EReal) := by
  have hd0 : 0 ≤ d := hstructured.1
  have : IsProbabilityMeasure (densityLaw f) := densityLaw_isProb f hf
  have : IsProbabilityMeasure uniformLaw := uniformLaw_isProb
  set u1 : ℝ → ℝ := fun t => utility M (typeAt t.toNNReal 0) with hu1
  set E : ℝ → ℝ := fun t => ∫ w in Set.Ioo (0:ℝ) 1, max (u1 t - d * w) 0 with hE
  have hU : ∀ a b : ℝ≥0, utility M (typeAt a b) = max (utility M (typeAt a 0)) (d * b) := by
    intro a b; exact structured_utility hS hchoice hstructured (typeAt a b)
  have hU0 : ∀ b : ℝ≥0, utility M (typeAt 0 b) = d * b := by
    intro b; rw [hU, utility_zero hM]; exact max_eq_right (mul_nonneg hd0 b.2)
  have hmeasU : Measurable (fun p : ℝ≥0 × ℝ≥0 => utility M (typeAt p.1 p.2)) :=
    (measurable_utility hM).comp measurable_typeAt
  have hUa : ∀ a : ℝ≥0, Measurable (fun b : ℝ≥0 => utility M (typeAt a b)) := fun a =>
    hmeasU.comp (measurable_const.prodMk measurable_id)
  have hinner : ∀ t, ∫ w in Set.Ioo (0:ℝ) 1, max (u1 t) (d * w) = d / 2 + E t := by
    intro t
    have h1 : (fun w => max (u1 t) (d * w)) = fun w => d * w + max (u1 t - d * w) 0 := by
      funext w; simp only [max_def]; split_ifs <;> linarith
    rw [h1, integral_add (integrableOn_Ioo_cont (by fun_prop)) (integrableOn_Ioo_cont (by fun_prop)),
      setIntegral_Ioo_mul_id]
  -- expected utility
  obtain ⟨hEUint, hEU, -⟩ :=
    expectedUtility_finite (densityLaw f) uniformLaw hF1.2.2.2.2 integrable_uniform_id M hM
  set h1 : ℝ≥0 → ℝ := fun a => ∫ b, utility M (typeAt a b) ∂uniformLaw with hh1
  have h1m : Measurable h1 :=
    (hmeasU.stronglyMeasurable.integral_prod_right' (ν := uniformLaw)).measurable
  have h1int : Integrable h1 (densityLaw f) := hEUint.integral_prod_left
  have h1val : ∀ t, h1 t.toNNReal = d / 2 + E t := by
    intro t
    simp only [h1]
    rw [integral_uniformLaw _ (hUa _), ← hinner t]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro w hw
    simp only
    rw [hU, Real.coe_toNNReal _ hw.1.le]
  have hX : ∫ p, utility M (typeAt p.1 p.2) ∂((densityLaw f).prod uniformLaw) =
      ∫ t in Set.Ioi 0, f t * (d / 2 + E t) := by
    rw [integral_prod _ hEUint]
    rw [show (fun x : ℝ≥0 => ∫ y, utility M (typeAt (x, y).1 (x, y).2) ∂uniformLaw) = h1 from rfl]
    rw [integral_densityLaw f hf h1 h1m]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _; simp only [h1val]
  have hPint : IntegrableOn (fun t => f t * (d / 2 + E t)) (Set.Ioi 0) :=
    (integrableOn_of_densityLaw f hf h1 h1m h1int).congr_fun (fun t _ => by simp only [h1val])
      measurableSet_Ioi
  -- item-1 supply
  obtain ⟨hGint, hs0⟩ := supply_item_one_density f hf hF1 hF2 uniformLaw M hM
  have hG_inner : ∀ t : ℝ, ∫ b, -deriv f (t, b).1 * (utility M (typeAt (t, b).1.toNNReal (t, b).2) -
      utility M (typeAt 0 (t, b).2)) ∂uniformLaw = -deriv f t * E t := by
    intro t
    show ∫ b, -deriv f t * (utility M (typeAt t.toNNReal b) - utility M (typeAt 0 b)) ∂uniformLaw = _
    rw [integral_uniformLaw (fun b => -deriv f t * (utility M (typeAt t.toNNReal b) -
      utility M (typeAt 0 b))) ((((hUa _).sub (hUa _))).const_mul _), hE, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro w hw
    simp only
    rw [hU, hU0, Real.coe_toNNReal _ hw.1.le, max_sub_self]
  have hs0' : supply (productLaw (densityLaw f) uniformLaw) M 0 =
      ∫ t in Set.Ioi 0, -deriv f t * E t := by
    rw [hs0, integral_prod _ hGint]
    congr 1; funext t; exact hG_inner t
  have hQint : IntegrableOn (fun t => -deriv f t * E t) (Set.Ioi 0) :=
    hGint.integral_prod_left.congr (Filter.Eventually.of_forall (fun t => hG_inner t))
  -- item-2 supply
  obtain ⟨hTint, hs1⟩ := supply_item_two_uniform (densityLaw f) M hM
  have hTm : Measurable (fun a : ℝ≥0 => utility M (typeAt a 1) - utility M (typeAt a 0)) :=
    (hmeasU.comp (measurable_id.prodMk measurable_const)).sub
      (hmeasU.comp (measurable_id.prodMk measurable_const))
  have hRval : ∀ t : ℝ, utility M (typeAt t.toNNReal 1) - utility M (typeAt t.toNNReal 0) =
      d - min d (u1 t) := by
    intro t; rw [hU t.toNNReal 1]; simp only [NNReal.coe_one, mul_one]
    exact max_sub_left _ _
  have hs1' : supply (productLaw (densityLaw f) uniformLaw) M 1 =
      ∫ t in Set.Ioi 0, f t * (d - min d (u1 t)) := by
    rw [hs1, integral_densityLaw f hf _ hTm]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _; simp only [hRval]
  have hRint : IntegrableOn (fun t => f t * (d - min d (u1 t))) (Set.Ioi 0) :=
    (integrableOn_of_densityLaw f hf _ hTm hTint).congr_fun (fun t _ => by simp only [hRval])
      measurableSet_Ioi
  -- normalization
  have hfint : IntegrableOn f (Set.Ioi 0) := by
    have := integrableOn_of_densityLaw f hf (fun _ => (1:ℝ)) measurable_const (integrable_const 1)
    simpa using this
  have hf1 : ∫ t in Set.Ioi 0, f t = 1 := by
    have := integral_densityLaw f hf (fun _ => (1:ℝ)) measurable_const
    simp at this
    exact this.symm
  have hgeq : ∀ t, (f t + deriv f t) * E t + c * f t * min d (u1 t) =
      f t * (d / 2 + E t) - (-deriv f t * E t) - c * (f t * (d - min d (u1 t))) -
        d * (1 / 2 - c) * f t := by
    intro t; ring
  have hgint := ((hPint.sub hQint).sub (hRint.const_mul c)).sub (hfint.const_mul (d * (1 / 2 - c)))
  refine ⟨hgint.congr_fun (fun t _ => (hgeq t).symm) measurableSet_Ioi, ?_⟩
  have hint_eq : ∫ t in Set.Ioi 0, ((f t + deriv f t) * E t + c * f t * min d (u1 t)) =
      (∫ t in Set.Ioi 0, f t * (d / 2 + E t)) - (∫ t in Set.Ioi 0, -deriv f t * E t) -
        c * (∫ t in Set.Ioi 0, f t * (d - min d (u1 t))) - d * (1 / 2 - c) * ∫ t in Set.Ioi 0, f t := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ => hgeq t)]
    have hA : IntegrableOn (fun t => f t * (d / 2 + E t) - -deriv f t * E t) (Set.Ioi 0) :=
      hPint.sub hQint
    have hR' : IntegrableOn (fun t => c * (f t * (d - min d (u1 t)))) (Set.Ioi 0) :=
      hRint.const_mul c
    have hB : IntegrableOn (fun t => f t * (d / 2 + E t) - -deriv f t * E t -
        c * (f t * (d - min d (u1 t)))) (Set.Ioi 0) := hA.sub hR'
    have hC : IntegrableOn (fun t => d * (1 / 2 - c) * f t) (Set.Ioi 0) := hfint.const_mul _
    rw [integral_sub hB hC, integral_sub hA hR', integral_sub hPint hQint,
      integral_const_mul, integral_const_mul]
  rw [lagrangian, hEU, hX, hs0', hs1', hint_eq, hf1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  rw [← EReal.coe_sub, EReal.coe_eq_coe_iff]
  ring
