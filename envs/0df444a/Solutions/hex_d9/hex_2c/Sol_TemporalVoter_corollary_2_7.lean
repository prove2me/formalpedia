-- Prove2me | solution 1 for TemporalVoter.corollary_2_7
-- status  : ACCEPTED   (prove)
-- author  : @holgerdell
-- created : 2026-12-04T09:39:26.353559+00:00
-- url     : https://prove2.me/submissions/22ea3c76-4833-43ed-8604-94d94bbd5875

import Theorems.hex_02.hex_97.Thm_TemporalVoter_lemma_2_4
import Theorems.hex_3b.hex_bd.Thm_TemporalVoter_lemma_2_5

open MeasureTheory ProbabilityTheory TemporalVoter

theorem solution {V : Type} [Fintype V] (T : TemporalGraph V) (σ₀ : V → Fin 2) :
    Supermartingale (fun t ω => T.vol (minoritySet T (ω t)))
      (Filtration.piLE (X := fun _ : ℕ => V → Fin 2)) (voterLaw T 2 σ₀) := by
  obtain ⟨hzero, hcompl⟩ := lemma_2_4 T σ₀
  have : IsProbabilityMeasure (voterLaw T 2 σ₀) := by
    unfold voterLaw
    infer_instance
  have hmin := lemma_2_5 hzero hcompl
  convert hmin using 1
  ext t ω
  by_cases h : T.vol (opinionZeroSet (ω t)) ≤ T.vol (opinionZeroSet (ω t))ᶜ
  · simp [minoritySet, h]
  · simp [minoritySet, h, min_eq_right (le_of_not_ge h)]
