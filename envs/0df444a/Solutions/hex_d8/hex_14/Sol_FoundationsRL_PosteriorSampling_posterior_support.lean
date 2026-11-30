-- Prove2me | solution 1 for FoundationsRL.PosteriorSampling.posterior_support
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:28:58.050374+00:00
-- url     : https://prove2.me/submissions/106409ef-d0db-43f8-83da-a44b1684809e

import Mathlib
import Definitions.hex_90.hex_64.Def_FoundationsRL_PosteriorSampling_posterior
import Theorems.hex_fc.hex_25.Thm_FoundationsRL_PosteriorSampling_jointLaw_fst

open MeasureTheory ProbabilityTheory BanditAlgorithm InformationTheory FoundationsRL.PosteriorSampling
open scoped ENNReal

namespace PSA_supp

lemma mean_mem_Icc (ν : Measure ℝ) [IsProbabilityMeasure ν] (h1 : ν (Set.Icc 0 1) = 1) :
    ∫ r, r ∂ν ∈ Set.Icc (0 : ℝ) 1 := by
  have hae : ∀ᵐ r ∂ν, r ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    have : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
      rw [prob_compl_eq_zero_iff measurableSet_Icc]; exact h1
    simpa [Set.compl_def] using this
  constructor
  · exact integral_nonneg_of_ae (hae.mono fun r hr => hr.1)
  · have hint : Integrable (fun r : ℝ => r) ν := by
      refine Integrable.of_bound (C := 1) (by fun_prop) ?_
      filter_upwards [hae] with r hr
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hr.1, hr.2]
    calc ∫ r, r ∂ν ≤ ∫ _r, (1 : ℝ) ∂ν := integral_mono_ae hint (integrable_const _)
          (hae.mono fun r hr => hr.2)
      _ = 1 := by simp

lemma ae_meanVec {A : ℕ} (μ : Measure (BanditModel A)) (hμ : RewardsInUnitInterval μ) :
    ∀ᵐ M ∂μ, ∀ a, meanReward M a ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [hμ] with M hM a
  haveI := (M.2 a).1
  exact mean_mem_Icc _ (hM a)

end PSA_supp

theorem solution {A : ℕ} [NeZero A] (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ] (sel : OptimalSelection A) (hμ : RewardsInUnitInterval μ) (π : BanditPolicy A) (t : ℕ) :
    ∀ᵐ h ∂histLaw μ π t, posterior μ sel π t h {z | ∀ a, z.2 a ∈ Set.Icc (0 : ℝ) 1} = 1 := by
  set g : BanditModel A × BanditHistory A t → BanditHistory A t × (Fin A × (Fin A → ℝ)) :=
    fun p => (p.2, (sel.toFun p.1, (fun a => meanReward p.1 a : Fin A → ℝ))) with hg
  have hgm : Measurable g := measurable_snd.prodMk
    ((sel.measurable.comp measurable_fst).prodMk (measurable_meanVec.comp measurable_fst))
  set ρ := (jointLaw μ π t).map g with hρdef
  set B : Set (Fin A × (Fin A → ℝ)) := {z | ∀ a, z.2 a ∈ Set.Icc (0 : ℝ) 1} with hB
  have hBm : MeasurableSet B := by
    rw [hB, Set.ofPred_forall]
    exact MeasurableSet.iInter fun a =>
      ((measurable_pi_apply a).comp measurable_snd) measurableSet_Icc
  have hfst : ρ.fst = histLaw μ π t := by
    rw [Measure.fst, hρdef, Measure.map_map measurable_fst hgm, histLaw]; rfl
  have hdis : histLaw μ π t ⊗ₘ posterior μ sel π t = ρ := by
    rw [← hfst]; exact Measure.disintegrate ρ ρ.condKernel
  have hzero : ρ (Set.univ ×ˢ Bᶜ) = 0 := by
    rw [hρdef, Measure.map_apply hgm (MeasurableSet.univ.prod hBm.compl)]
    have hpre : g ⁻¹' (Set.univ ×ˢ Bᶜ) =
        Prod.fst ⁻¹' {M : BanditModel A | ¬ ∀ a, meanReward M a ∈ Set.Icc (0 : ℝ) 1} := by
      ext p; simp [hg, hB]
    have hMm : MeasurableSet {M : BanditModel A | ¬ ∀ a, meanReward M a ∈ Set.Icc (0 : ℝ) 1} := by
      have : MeasurableSet {M : BanditModel A | ∀ a, meanReward M a ∈ Set.Icc (0 : ℝ) 1} := by
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun a => (measurable_meanReward a) measurableSet_Icc
      exact this.compl
    rw [hpre, ← Measure.map_apply measurable_fst hMm, jointLaw_fst]
    have := PSA_supp.ae_meanVec μ hμ
    rwa [ae_iff] at this
  rw [← hdis, Measure.compProd_apply (MeasurableSet.univ.prod hBm.compl)] at hzero
  rw [lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left
    (MeasurableSet.univ.prod hBm.compl))] at hzero
  filter_upwards [hzero] with h hh
  have : posterior μ sel π t h Bᶜ = 0 := by simpa using hh
  rwa [prob_compl_eq_zero_iff hBm] at this
