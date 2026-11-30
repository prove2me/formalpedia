-- Prove2me | solution 1 for FoundationsRL.PosteriorSampling.round_regret_eq_posterior_means
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:29:06.368754+00:00
-- url     : https://prove2.me/submissions/88206070-45e1-4297-a70b-6474f7d9e71b

import Mathlib
import Definitions.hex_86.hex_88.Def_FoundationsRL_PosteriorSampling_IsPosteriorSampling
import Definitions.hex_90.hex_64.Def_FoundationsRL_PosteriorSampling_posterior
import Definitions.hex_76.hex_6e.Def_FoundationsRL_PosteriorSampling_roundLaw
import Theorems.hex_fc.hex_25.Thm_FoundationsRL_PosteriorSampling_jointLaw_fst
import Theorems.hex_6a.hex_c0.Thm_FoundationsRL_PosteriorSampling_roundLaw_select_posterior
import Theorems.hex_9c.hex_1e.Thm_FoundationsRL_PosteriorSampling_select_eq_optPosterior

open MeasureTheory ProbabilityTheory BanditAlgorithm InformationTheory FoundationsRL.PosteriorSampling
open scoped ENNReal

namespace PSB

lemma postJoint_eq {A : ℕ} [NeZero A] (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ]
    (sel : OptimalSelection A) (π : BanditPolicy A) (t : ℕ) :
    (jointLaw μ π t).map (fun p => (p.2, (sel.toFun p.1, (fun a => meanReward p.1 a : Fin A → ℝ))))
      = histLaw μ π t ⊗ₘ posterior μ sel π t := by
  have hm : Measurable (fun p : BanditModel A × BanditHistory A t =>
      (p.2, (sel.toFun p.1, (fun a => meanReward p.1 a : Fin A → ℝ)))) :=
    measurable_snd.prodMk ((sel.measurable.comp measurable_fst).prodMk
      (measurable_meanVec.comp measurable_fst))
  have hfst : ((jointLaw μ π t).map (fun p => (p.2, (sel.toFun p.1,
      (fun a => meanReward p.1 a : Fin A → ℝ))))).fst = histLaw μ π t := by
    rw [Measure.fst, Measure.map_map measurable_fst hm]; rfl
  set ρ := (jointLaw μ π t).map (fun p => (p.2, (sel.toFun p.1,
      (fun a => meanReward p.1 a : Fin A → ℝ)))) with hρ
  have hd : ρ.fst ⊗ₘ ρ.condKernel = ρ := Measure.disintegrate ρ ρ.condKernel
  rw [← hd]
  rw [hfst]; rfl

/-- Mean rewards are integrable under the posterior, for almost every history. -/
lemma posterior_integrable {A : ℕ} [NeZero A] (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ]
    (sel : OptimalSelection A) (hint : ∀ a, Integrable (fun M => meanReward M a) μ)
    (π : BanditPolicy A) (t : ℕ) :
    ∀ᵐ h ∂histLaw μ π t, ∀ a, Integrable (fun w : Fin A × (Fin A → ℝ) => w.2 a)
      (posterior μ sel π t h) := by
  rw [ae_all_iff]
  intro a
  have hψm : Measurable (fun p : BanditModel A × BanditHistory A t =>
      (p.2, (sel.toFun p.1, (fun a => meanReward p.1 a : Fin A → ℝ)))) :=
    measurable_snd.prodMk ((sel.measurable.comp measurable_fst).prodMk
      (measurable_meanVec.comp measurable_fst))
  have hgm : Measurable (fun x : BanditHistory A t × (Fin A × (Fin A → ℝ)) => x.2.2 a) :=
    (measurable_pi_apply a).comp (measurable_snd.comp measurable_snd)
  have h1 : Integrable (fun p : BanditModel A × BanditHistory A t => meanReward p.1 a)
      (jointLaw μ π t) := by
    have := hint a
    rw [← jointLaw_fst μ π t] at this
    exact this.comp_measurable measurable_fst
  have h2 : Integrable (fun x : BanditHistory A t × (Fin A × (Fin A → ℝ)) => x.2.2 a)
      (histLaw μ π t ⊗ₘ posterior μ sel π t) := by
    rw [← postJoint_eq]
    exact (integrable_map_measure hgm.aestronglyMeasurable hψm.aemeasurable).2 h1
  exact (h2.ae_of_compProd)

lemma diag_eq {A : ℕ} :
    (fun w : Fin A × (Fin A → ℝ) => w.2 w.1) =
      fun w => ∑ b, ({w : Fin A × (Fin A → ℝ) | w.1 = b}).indicator (fun w => w.2 b) w := by
  funext w
  rw [Finset.sum_eq_single w.1]
  · simp
  · intro b _ hb
    simp [Set.indicator, Ne.symm hb]
  · simp

lemma mul_integral_cond {β : Type*} [MeasurableSpace β] (ν : Measure β) [IsFiniteMeasure ν]
    {s : Set β} (f : β → ℝ) :
    (ν s).toReal * ∫ x, f x ∂(cond ν s) = ∫ x in s, f x ∂ν := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← mul_assoc]
  by_cases h0 : (ν s).toReal = 0
  · have hs : ν s = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).1 h0 with h | h
      · exact h
      · exact absurd h (measure_ne_top ν s)
    rw [h0, zero_mul, Measure.restrict_eq_zero.2 hs, integral_zero_measure, zero_mul]
  · rw [mul_inv_cancel₀ h0, one_mul]

end PSB

open PSB in
theorem solution {A : ℕ} [NeZero A]
    (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ] (sel : OptimalSelection A)
    (hint : ∀ a, Integrable (fun M => meanReward M a) μ) (π : BanditPolicy A) (T : ℕ) (hπ : IsPosteriorSampling μ sel π T) (t : ℕ) (ht : t < T) :
    ∀ᵐ h ∂histLaw μ π t,
      ∫ z, (z.2.2.2 z.2.2.1 - z.2.2.2 z.1) ∂roundLaw μ sel π t h =
        ∑ a, (π.select t h {a}).toReal *
          (postMeanGiven μ sel π t h a a - postMean μ sel π t h a) := by
  filter_upwards [roundLaw_select_posterior μ sel π t, select_eq_optPosterior μ sel π T hπ t ht,
    posterior_integrable μ sel hint π t] with h hprod hsel hint'
  set P := posterior μ sel π t h with hP
  set K := π.select t h with hK
  have hg : Measurable (fun z : RoundOutcome A => (z.1, z.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  set G : Fin A × (Fin A × (Fin A → ℝ)) → ℝ := fun p => p.2.2 p.2.1 - p.2.2 p.1 with hG
  have hGm : Measurable G := by
    have h1 : Measurable (fun p : Fin A × (Fin A × (Fin A → ℝ)) => p.2.2 p.2.1) := by
      have : (fun p : Fin A × (Fin A × (Fin A → ℝ)) => p.2.2 p.2.1) =
          fun p => ∑ b, ({p : Fin A × (Fin A × (Fin A → ℝ)) | p.2.1 = b}).indicator
            (fun p => p.2.2 b) p := by
        funext p
        rw [Finset.sum_eq_single p.2.1]
        · simp
        · intro b _ hb; simp [Set.indicator, Ne.symm hb]
        · simp
      rw [this]
      refine Finset.measurable_sum _ (fun b _ => Measurable.indicator ?_ ?_)
      · exact (measurable_pi_apply b).comp (measurable_snd.comp measurable_snd)
      · exact (measurable_fst.comp measurable_snd) (MeasurableSet.singleton b)
    have h2 : Measurable (fun p : Fin A × (Fin A × (Fin A → ℝ)) => p.2.2 p.1) := by
      have : (fun p : Fin A × (Fin A × (Fin A → ℝ)) => p.2.2 p.1) =
          fun p => ∑ b, ({p : Fin A × (Fin A × (Fin A → ℝ)) | p.1 = b}).indicator
            (fun p => p.2.2 b) p := by
        funext p
        rw [Finset.sum_eq_single p.1]
        · simp
        · intro b _ hb; simp [Set.indicator, Ne.symm hb]
        · simp
      rw [this]
      refine Finset.measurable_sum _ (fun b _ => Measurable.indicator ?_ ?_)
      · exact (measurable_pi_apply b).comp (measurable_snd.comp measurable_snd)
      · exact measurable_fst (MeasurableSet.singleton b)
    exact h1.sub h2
  -- integrability facts under P
  have hdiagInt : Integrable (fun w : Fin A × (Fin A → ℝ) => w.2 w.1) P := by
    rw [diag_eq]
    refine integrable_finsetSum _ (fun b _ => (hint' b).indicator ?_)
    exact measurable_fst (MeasurableSet.singleton b)
  have hLHS : ∫ z, (z.2.2.2 z.2.2.1 - z.2.2.2 z.1) ∂roundLaw μ sel π t h = ∫ p, G p ∂(K.prod P) := by
    rw [← hprod, integral_map hg.aemeasurable hGm.aestronglyMeasurable]
  have hGint : Integrable G (K.prod P) := by
    rw [integrable_prod_iff hGm.aestronglyMeasurable]
    exact ⟨Filter.Eventually.of_forall fun a => hdiagInt.sub (hint' a), Integrable.of_finite⟩
  rw [hLHS, integral_prod G hGint]
  have hinner : ∀ a, ∫ w, G (a, w) ∂P = ∫ w, w.2 w.1 ∂P - postMean μ sel π t h a := by
    intro a
    simp only [hG]
    rw [integral_sub hdiagInt (hint' a)]
    rfl
  simp_rw [hinner]
  rw [integral_fintype Integrable.of_finite]
  have hKsum : ∑ a, K.real {a} = 1 := by
    rw [sum_measureReal_singleton]
    simp
  -- diagonal term
  have hdiag : ∑ a, (K {a}).toReal * postMeanGiven μ sel π t h a a = ∫ w, w.2 w.1 ∂P := by
    have hKa : ∀ a, (K {a}).toReal = (P {w | w.1 = a}).toReal := by
      intro a
      rw [hsel, optPosterior, Measure.map_apply measurable_fst (MeasurableSet.singleton a)]
      rfl
    simp_rw [hKa, postMeanGiven, ← hP, mul_integral_cond]
    rw [diag_eq, integral_finsetSum (μ := P) Finset.univ
      (f := fun b w => ({w : Fin A × (Fin A → ℝ) | w.1 = b}).indicator (fun w => w.2 b) w)
      (fun b _ => (hint' b).indicator (measurable_fst (MeasurableSet.singleton b)))]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    exact (integral_indicator (measurable_fst (MeasurableSet.singleton b) :
      MeasurableSet {w : Fin A × (Fin A → ℝ) | w.1 = b})).symm
  simp_rw [mul_sub, Finset.sum_sub_distrib, hdiag, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hKsum, one_mul]
  rfl
