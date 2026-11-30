-- Prove2me | solution 1 for FoundationsRL.PosteriorSampling.jointLaw_fst
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:28:55.111831+00:00
-- url     : https://prove2.me/submissions/52541759-6e17-4058-bfe2-cea9a51e2218

import Mathlib
import Definitions.hex_d4.hex_66.Def_FoundationsRL_PosteriorSampling_jointLaw

open MeasureTheory ProbabilityTheory BanditAlgorithm InformationTheory FoundationsRL.PosteriorSampling
open scoped ENNReal

theorem solution {A : ℕ} (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ] (π : BanditPolicy A) (n : ℕ) :
    (jointLaw μ π n).map Prod.fst = μ := by
  induction n with
  | zero =>
    rw [jointLaw]
    erw [Measure.map_map measurable_fst
      (measurable_id.prodMk measurable_const : Measurable fun M : BanditModel A => (id M,
        (fun t => t.elim0 : BanditHistory A 0)))]
    exact Measure.map_id
  | succ n ih =>
    rw [jointLaw, extendLaw, Measure.map_map measurable_fst]
    · have : (Prod.fst ∘ fun x : (BanditModel A × BanditHistory A n) × (Fin A × ℝ) =>
          (x.1.1, appendRound x.1.2 x.2)) = Prod.fst ∘ Prod.fst := rfl
      rw [this, ← Measure.map_map measurable_fst measurable_fst]
      have h2 : (jointLaw μ π n ⊗ₘ stepKernel (π.select n)).map Prod.fst = jointLaw μ π n :=
        Measure.fst_compProd _ _
      rw [h2, ih]
    · exact (measurable_fst.comp measurable_fst).prodMk
        (measurable_appendRound.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
