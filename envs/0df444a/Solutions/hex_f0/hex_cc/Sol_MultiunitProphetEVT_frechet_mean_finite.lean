-- Prove2me | solution 1 for MultiunitProphetEVT.frechet_mean_finite
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:47:32.894461+00:00
-- url     : https://prove2.me/submissions/beafc11b-f100-4f22-85c2-168153139c58

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Theorems.hex_4a.hex_d5.Thm_MultiunitProphetEVT_frechet_tail_integral

open MultiunitProphetEVT MeasureTheory ProbabilityTheory Filter Set

private lemma meas_Ioi_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    μ (Ioi t) = ENNReal.ofReal (tailF μ t) := by
  have h1 : Ioi t = (Iic t)ᶜ := by ext; simp
  rw [h1, prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf, tailF,
    ENNReal.ofReal_sub _ (cdf_nonneg μ t), ENNReal.ofReal_one]

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) :
    Integrable (fun x : ℝ => x) μ := by
  obtain ⟨hint, -, -, -⟩ := frechet_tail_integral μ γ hγ hD
  have hnn : 0 ≤ᵐ[μ] (fun x : ℝ => x) := by
    rw [EventuallyLE, ae_iff]
    have : {a : ℝ | ¬ (0 : ℝ → ℝ) a ≤ a} = Iio 0 := by ext; simp
    rw [this]; exact hμ
  refine ⟨aestronglyMeasurable_id, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hnn]
  rw [lintegral_eq_lintegral_meas_lt μ hnn aemeasurable_id]
  have heq : ∀ t : ℝ, μ {a : ℝ | t < a} = ENNReal.ofReal (tailF μ t) := fun t => meas_Ioi_eq μ t
  simp_rw [heq]
  have hF : 0 ≤ᵐ[volume.restrict (Ioi 0)] tailF μ :=
    Eventually.of_forall (fun t => by
      simp only [Pi.zero_apply, tailF]; linarith [cdf_le_one μ t])
  rw [← ofReal_integral_eq_lintegral_ofReal (hint 0) hF]
  exact ENNReal.ofReal_lt_top
