-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.chronologicalMeanControlsFundedCash
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:04:37.599072+00:00
-- url     : https://prove2.me/submissions/34d98039-861c-461f-9995-92e056e6afd2

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

open scoped Classical in
theorem solution (μ : Measure ℝ) [IsFiniteMeasure μ]
    (X D R B d : ℝ → ℝ) (hmX : Measurable X) (hmD : Measurable D)
    (hmR : Measurable R) (hmB : Measurable B) (hd : Continuous d)
    (M : ℝ) (hM : 0 ≤ M) (hdb : ∀ y, ‖d y‖ ≤ M)
    (hB : ∀ t, 0 ≤ B t ∧ B t ≤ 1) (A : Set ℝ) (hA : MeasurableSet A)
    (x C α : ℝ) (hα : 0 ≤ α) (hgrad : ∀ y ∈ Icc (0:ℝ) C, α ≤ d y)
    (hU : ∀ᵐ t ∂μ.restrict A, x+X t-D t ∈ Icc (0:ℝ) C)
    (hFund : ∀ᵐ t ∂μ.restrict A, 0 ≤ R t-D t ∧ R t-D t ≤ x+X t-D t) :
    α*(∫ t in A, B t ∂μ) ≤
      ∫ t in A, B t*(∫ u in Ioo (0:ℝ) 1, d (x+X t-((1-u)*D t+u*R t))) ∂μ := by
  let V := (volume : Measure ℝ).restrict (Ioo (0:ℝ) 1)
  have hV : V univ = 1 := by simp [V,Measure.restrict_apply,Real.volume_Ioo]
  letI : IsFiniteMeasure V := ⟨by rw [hV]; exact ENNReal.one_lt_top⟩
  let F (t u : ℝ) := d (x+X t-((1-u)*D t+u*R t))
  have hm : Measurable (Function.uncurry F) := by
    exact hd.measurable.comp
      ((measurable_const.add (hmX.comp measurable_fst)).sub
        (((measurable_const.sub measurable_snd).mul (hmD.comp measurable_fst)).add
          (measurable_snd.mul (hmR.comp measurable_fst))))
  have hFi (t : ℝ) : Integrable (F t) V := by
    apply (integrable_const M).mono ((hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    exact Eventually.of_forall (fun u => (hdb _).trans (le_abs_self M))
  have hμ : Integrable (fun t => B t*(∫ u, F t u ∂V)) (μ.restrict A) := by
    have H (t : ℝ) : ‖∫ u, F t u ∂V‖ ≤ M := by
      refine (norm_integral_le_integral_norm (μ := V) (F t)).trans ?_
      refine (integral_mono (hFi t).norm (integrable_const M) (fun u => hdb _)).trans_eq ?_
      simp [Measure.real_def,hV]
    apply (integrable_const M).mono
      ((hmB.mul (hm.stronglyMeasurable.integral_prod_right.measurable)).aestronglyMeasurable)
    apply Eventually.of_forall
    intro t
    change ‖B t*(∫ u,F t u ∂V)‖ ≤ ‖M‖
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hB t).1]
    exact ((mul_le_mul (hB t).2 (H t) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)).trans (le_abs_self M)
  have hB' : Integrable B (μ.restrict A) :=
    Integrable.of_mem_Icc _ _ hmB.aemeasurable (ae_of_all _ hB)
  rw [← integral_const_mul]
  apply integral_mono_ae (hB'.const_mul α) hμ
  filter_upwards [hU,hFund] with t ht hfund
  change α*B t ≤ B t*(∫ u, F t u ∂V)
  rw [mul_comm α (B t)]
  apply mul_le_mul_of_nonneg_left _ (hB t).1
  have H (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
      0 ≤ u*(R t-D t) ∧ u*(R t-D t) ≤ x+X t-D t :=
    ⟨mul_nonneg hu.1.le hfund.1,by
      have hh : u*(R t-D t) ≤ 1*(R t-D t) :=
        mul_le_mul_of_nonneg_right hu.2.le hfund.1
      rw [one_mul] at hh
      exact hh.trans hfund.2⟩
  calc
    α = ∫ u, α ∂V := by simp [Measure.real_def,hV]
    _ ≤ _ := by
      apply integral_mono_ae (integrable_const _) (hFi t)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu
      apply hgrad
      change x+X t-((1-u)*D t+u*R t) ∈ Icc (0:ℝ) C
      rw [show x+X t-((1-u)*D t+u*R t) = x+X t-D t-u*(R t-D t) by ring]
      exact ⟨sub_nonneg.mpr (H u hu).2, (sub_le_self _ (H u hu).1).trans ht.2⟩
