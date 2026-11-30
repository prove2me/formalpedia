-- Prove2me | solution 1 for MaxSpectralRisk.Duality.Supplement.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:17:31.781129+00:00
-- url     : https://prove2.me/submissions/65418e02-0604-4358-8f67-d5133f387554

import Mathlib
import Definitions.hex_ac.hex_dd.Def_MaxSpectralRisk_Duality_Supplement_Correspondence
import Definitions.hex_ac.hex_7d.Def_MaxSpectralRisk_Duality_Supplement_Envelope

open MaxSpectralRisk
open MaxSpectralRisk.Duality
open MaxSpectralRisk.Duality.Supplement

open MeasureTheory Filter Topology

/-- Lemma 6, p. 16: both absolute continuity and the finite density bound
survive weak convergence of the two sequences of probability measures. -/
theorem solution {W : Type*} [TopologicalSpace W] [PolishSpace W]
    [MeasurableSpace W] [BorelSpace W]
    (πs Θs : ℕ → ProbabilityMeasure W) (π Θ : ProbabilityMeasure W)
    (M : ℝ) (hM : 1 ≤ M)
    (hπ : Tendsto πs atTop (𝓝 π)) (hΘ : Tendsto Θs atTop (𝓝 Θ))
    (habs : ∀ k, (Θs k : Measure W) ≪ (πs k : Measure W))
    (hbound : ∀ k, ∀ᵐ w ∂(πs k : Measure W),
      (Θs k : Measure W).rnDeriv (πs k : Measure W) w ≤ ENNReal.ofReal M) :
    (Θ : Measure W) ≪ (π : Measure W) ∧
      ∀ᵐ w ∂(π : Measure W), (Θ : Measure W).rnDeriv (π : Measure W) w ≤
        ENNReal.ofReal M := by
          set c : ENNReal := ENNReal.ofReal M with hc
          have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
          have hk : ∀ k, (Θs k : Measure W) ≤ c • (πs k : Measure W) := by
            intro k
            rw [← Measure.withDensity_rnDeriv_eq (Θs k : Measure W) (πs k : Measure W) (habs k),
              ← withDensity_const]
            exact withDensity_mono (hbound k)
          have hf : ∀ f : BoundedContinuousFunction W NNReal, ∫⁻ x, (f x : ENNReal) ∂(Θ : Measure W) ≤
              c * ∫⁻ x, (f x : ENNReal) ∂(π : Measure W) := by
            intro f
            have h1 := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hΘ) f
            have h2 := ENNReal.Tendsto.const_mul
              ((ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hπ) f) (Or.inr hctop)
            refine le_of_tendsto_of_tendsto' h1 h2 (fun k => ?_)
            calc ∫⁻ x, (f x : ENNReal) ∂(Θs k : Measure W)
                ≤ ∫⁻ x, (f x : ENNReal) ∂(c • (πs k : Measure W)) := lintegral_mono' (hk k) le_rfl
              _ = c * ∫⁻ x, (f x : ENNReal) ∂(πs k : Measure W) := by
                  rw [lintegral_smul_measure]; rfl
          have hclosed : ∀ F : Set W, IsClosed F → (Θ : Measure W) F ≤ c * (π : Measure W) F := by
            intro F hF
            have h1 := HasOuterApproxClosed.tendsto_lintegral_apprSeq hF (Θ : Measure W)
            have h2 := ENNReal.Tendsto.const_mul
              (HasOuterApproxClosed.tendsto_lintegral_apprSeq hF (π : Measure W)) (Or.inr hctop)
            exact le_of_tendsto_of_tendsto' h1 h2 (fun n => hf _)
          have hle : (Θ : Measure W) ≤ c • (π : Measure W) := by
            refine Measure.le_iff.mpr fun s hs => ?_
            rw [Measure.smul_apply, smul_eq_mul,
              hs.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top _ s)]
            refine iSup_le fun K => iSup_le fun hKs => iSup_le fun hK => ?_
            exact (hclosed K hK).trans (mul_le_mul_right (measure_mono hKs) c)
          have hac : (Θ : Measure W) ≪ (π : Measure W) := by
            intro s hs
            have := Measure.le_iff'.mp hle s
            rw [Measure.smul_apply, hs, smul_zero] at this
            exact le_antisymm this bot_le
          refine ⟨hac, ?_⟩
          refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
            (fun s hs _ => ?_)
          rw [Measure.setLIntegral_rnDeriv hac, setLIntegral_const]
          have := Measure.le_iff'.mp hle s
          rwa [Measure.smul_apply, smul_eq_mul] at this
