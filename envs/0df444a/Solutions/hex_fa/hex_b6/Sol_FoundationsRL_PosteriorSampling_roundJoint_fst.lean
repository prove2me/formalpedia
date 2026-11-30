-- Prove2me | solution 1 for FoundationsRL.PosteriorSampling.roundJoint_fst
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:28:56.80342+00:00
-- url     : https://prove2.me/submissions/8cc0aafd-9f09-4ee5-8fe0-5d13018ef970

import Mathlib
import Theorems.hex_b5.hex_78.Thm_FoundationsRL_PosteriorSampling_roundJoint_eq

open MeasureTheory ProbabilityTheory BanditAlgorithm InformationTheory FoundationsRL.PosteriorSampling
open scoped ENNReal

theorem solution {A : ℕ} (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ] (sel : OptimalSelection A) (π : BanditPolicy A) (t : ℕ) :
    (roundJoint μ sel π t).fst = histLaw μ π t := by
  rw [roundJoint_eq, Measure.fst, Measure.map_map measurable_fst, histLaw]
  · have : (Prod.fst ∘ fun x : (BanditModel A × BanditHistory A t) × (Fin A × ℝ) =>
        (x.1.2, (x.2.1, x.2.2, sel.toFun x.1.1, (fun a => meanReward x.1.1 a : Fin A → ℝ)))) =
        Prod.snd ∘ Prod.fst := rfl
    rw [this, ← Measure.map_map measurable_snd measurable_fst]
    congr 1
    exact Measure.fst_compProd _ _
  · exact (measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_snd).prodMk ((measurable_snd.comp measurable_snd).prodMk
      ((sel.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_meanVec.comp (measurable_fst.comp measurable_fst)))))
