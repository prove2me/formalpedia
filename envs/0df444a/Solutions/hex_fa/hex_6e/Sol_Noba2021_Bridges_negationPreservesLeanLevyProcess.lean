-- Prove2me | solution 1 for Noba2021.Bridges.negationPreservesLeanLevyProcess
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:41:54.30404+00:00
-- url     : https://prove2.me/submissions/fa3b8ba3-63f1-4e19-83da-aee3efee27b1

import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P) :
    IsLevyProcess (fun t ω => -X t ω) P := by
  let Y (t : ℝ≥0) (ω : Ω) := -X t ω
  have he (s t : ℝ≥0) : increment Y s t = (fun z : ℝ => -z) ∘ increment X s t := by
    funext ω
    simp only [increment,Y,Function.comp_def]
    ring
  refine ⟨?_,?_,?_,?_⟩
  · funext ω
    change -X 0 ω=0
    rw [hX.start_zero]
    simp
  · intro n u hu
    change iIndepFun (fun k : Fin n => increment Y (u k.castSucc) (u k.succ)) P
    simp_rw [he]
    exact (hX.indep_increments n u hu).comp (fun (_ : Fin n) (z : ℝ) => -z) (fun _ => measurable_neg)
  · intro s t
    change IdentDistrib (increment Y s (s+t)) (increment Y 0 t) P P
    rw [he,he]
    exact (hX.stationary_increments s t).comp measurable_neg
  · filter_upwards [hX.cadlag_ae] with ω ho
    intro t
    obtain ⟨l,hl⟩ := (ho t).2
    exact ⟨(ho t).1.neg,⟨-l,hl.neg⟩⟩
