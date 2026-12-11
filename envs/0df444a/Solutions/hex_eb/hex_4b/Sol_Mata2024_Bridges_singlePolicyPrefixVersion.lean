-- Prove2me | solution 1 for Mata2024.Bridges.singlePolicyPrefixVersion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:59:14.630674+00:00
-- url     : https://prove2.me/submissions/221caa0b-5542-4fae-9af7-273153621626

import Theorems.hex_c7.hex_0a.Thm_Mata2024_Bridges_completedObservationRealVersion
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (A : ℝ≥0→Ω→ℝ) (hA : Adapted F A) :
    ∃ G : (t : ℝ≥0) → (Iic t → ℝ) → ℝ,
      (∀ t, Measurable (G t)) ∧ ∀ t, ∀ᵐ ω ∂P,
        A t ω = G t (fun s => M.X s.val ω) := by
  have H (t : ℝ≥0) :=
    Mata2024.Bridges.completedObservationRealVersion P
      (fun ω (s : Iic t) => M.X s.val ω) (A t) (by
        have J : (inferInstance : MeasurableSpace (Iic t → ℝ)).comap (fun ω s => M.X s.val ω) =
            PerfCorrMSQ.natFiltr M.X t := by
          rw [MeasurableSpace.comap_process_pi,PerfCorrMSQ.natFiltr,iSup_subtype]
          rfl
        rw [J,← M.natural t]
        exact hA t)
  choose g hm hg using H
  exact ⟨g,hm,hg⟩
