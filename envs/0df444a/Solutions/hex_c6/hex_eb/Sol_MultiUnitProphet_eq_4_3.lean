-- Prove2me | solution 1 for MultiUnitProphet.eq_4_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T15:22:24.922671+00:00
-- url     : https://prove2.me/submissions/5985975c-ec5f-4c59-a3e0-95df3f428407

import Mathlib
import Definitions.hex_7f.hex_f9.Def_MultiUnitProphet_Model

open MeasureTheory Filter Topology ProbabilityTheory Finset
open scoped ENNReal NNReal

theorem solution (k n : ℕ) (hk : 1 ≤ k) (F : Fin n → Measure ℝ)
    (hF : MultiUnitProphet.IsInstance F) (p : ℝ) :
    ENNReal.ofReal (MultiUnitProphet.delta k F p) * MultiUnitProphet.surplus F p ≤
      MultiUnitProphet.utility k F p := by
  classical
  have : ∀ t, IsProbabilityMeasure (F t) := fun t => (hF t).1
  set μ := Measure.pi F with hμ
  set S : Set (Fin n → ℝ) := {v | MultiUnitProphet.Xp p v < k} with hS
  have hind : iIndepFun (fun t (v : Fin n → ℝ) => v t) μ :=
    iIndepFun_pi (X := fun _ x => x) (fun _ => aemeasurable_id)
  have key : ∀ t : Fin n, μ S * ∫⁻ v, ENNReal.ofReal (v t - p) ∂μ ≤
      ∫⁻ v, (if MultiUnitProphet.buys k p v t then ENNReal.ofReal (v t - p) else 0) ∂μ := by
    intro t
    let T : Finset (Fin n) := (univ : Finset (Fin n)).erase t
    let f : (({t} : Finset (Fin n)) → ℝ) → ℝ≥0∞ :=
      fun x => ENNReal.ofReal (x ⟨t, mem_singleton_self t⟩ - p)
    let c : (T → ℝ) → ℕ := fun y => ∑ s : T, if p ≤ y s then 1 else 0
    let g : (T → ℝ) → ℝ≥0∞ := fun y => if c y < k then 1 else 0
    let a : (Fin n → ℝ) → (({t} : Finset (Fin n)) → ℝ) := fun v i => v i
    let b : (Fin n → ℝ) → (T → ℝ) := fun v i => v i
    have ham : Measurable a := measurable_pi_lambda _ (fun i => measurable_pi_apply _)
    have hbm : Measurable b := measurable_pi_lambda _ (fun i => measurable_pi_apply _)
    have hfm : Measurable f :=
      ENNReal.measurable_ofReal.comp ((measurable_pi_apply _).sub measurable_const)
    have hcm : Measurable c :=
      Finset.measurable_sum _ (fun s _ => Measurable.ite
        (measurableSet_le measurable_const (measurable_pi_apply s)) measurable_const
        measurable_const)
    have hAm : MeasurableSet {v : Fin n → ℝ | c (b v) < k} :=
      (hcm.comp hbm) measurableSet_Iio
    have hgm : Measurable g := Measurable.ite (hcm measurableSet_Iio) measurable_const
      measurable_const
    have hI : IndepFun (f ∘ a) (g ∘ b) μ :=
      (hind.indepFun_finset {t} T (by simp [T]) (fun _ => measurable_pi_apply _)).comp hfm hgm
    have hcount : ∀ v : Fin n → ℝ, c (b v) = (T.filter (fun s => p ≤ v s)).card := by
      intro v
      simp only [c, b]
      rw [Finset.sum_coe_sort T (fun s => if p ≤ v s then 1 else 0), Finset.card_filter]
    have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hfm.comp ham)
      (hgm.comp hbm) hI
    have hgA : ∫⁻ v, (g ∘ b) v ∂μ = μ {v | c (b v) < k} := by
      rw [← lintegral_indicator_one hAm]
      congr 1; ext v
      simp only [Function.comp, g, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
    have hSA : μ S ≤ μ {v | c (b v) < k} := by
      apply measure_mono
      intro v hv
      simp only [hS, Set.mem_ofPred_eq, MultiUnitProphet.Xp] at hv ⊢
      rw [hcount]
      refine lt_of_le_of_lt (Finset.card_le_card ?_) hv
      intro s; simp [T]
    calc μ S * ∫⁻ v, ENNReal.ofReal (v t - p) ∂μ
        = (∫⁻ v, (f ∘ a) v ∂μ) * μ S := by rw [mul_comm]; rfl
      _ ≤ (∫⁻ v, (f ∘ a) v ∂μ) * ∫⁻ v, (g ∘ b) v ∂μ := by rw [hgA]; gcongr
      _ = ∫⁻ v, ((f ∘ a) * (g ∘ b)) v ∂μ := hmul.symm
      _ ≤ _ := by
        apply lintegral_mono
        intro v
        simp only [Pi.mul_apply, Function.comp, f, g, a]
        by_cases hbuy : MultiUnitProphet.buys k p v t
        · rw [if_pos hbuy]
          split_ifs <;> simp
        · rw [if_neg hbuy]
          split_ifs with hc
          · rw [mul_one, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
            by_contra hlt
            apply hbuy
            refine ⟨by linarith [not_le.mp hlt], ?_⟩
            refine lt_of_le_of_lt ?_ hc
            rw [hcount]
            apply Finset.card_le_card
            intro s hs
            simp only [mem_filter, mem_univ, true_and] at hs
            simp [T, hs.2, ne_of_lt hs.1]
          · simp
  have hsup : ∀ (s : Finset (Fin n)) (h : Fin n → (Fin n → ℝ) → ℝ≥0∞),
      ∑ t ∈ s, ∫⁻ v, h t v ∂μ ≤ ∫⁻ v, ∑ t ∈ s, h t v ∂μ := by
    intro s h
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [sum_insert ha]
      simp_rw [sum_insert ha]
      exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)
  have hdelta : ENNReal.ofReal (MultiUnitProphet.delta k F p) = μ S := ofReal_measureReal
  rw [hdelta, MultiUnitProphet.surplus, MultiUnitProphet.utility, Finset.mul_sum]
  exact (Finset.sum_le_sum fun t _ => key t).trans (hsup _ _)
