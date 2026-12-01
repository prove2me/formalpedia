-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.inverseClockSurvivalStoppedMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T23:57:32.355841+00:00
-- url     : https://prove2.me/submissions/5a384f2c-9ddd-4311-b696-3ce0b361769c

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Theorems.hex_be.hex_b2.Thm_Kyprianou_Ch06_WorkerC_stoppedInformationCharacterisation
import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.MeasurableSpace.Defs
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (F : NNReal → MeasurableSpace Omega)
    (T : Omega → WithTop NNReal)
    (hStop : Kyprianou.Ch06.IsStopTime F T) :
    @MeasurableSet Omega (Kyprianou.Ch06.InformationAtStop F T) {w | T w ≠ ⊤} := by
  rw [Kyprianou.Ch06.WorkerC.stoppedInformationCharacterisation F T hStop]
  intro t
  have hEq : {w | T w ≠ ⊤} ∩ {w | T w ≤ (t : WithTop NNReal)} =
      {w | T w ≤ (t : WithTop NNReal)} := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, h2⟩
      exact h2
    · intro h2
      refine ⟨?_, h2⟩
      intro hTop
      rw [hTop] at h2
      have hle : (t : WithTop NNReal) ≤ ⊤ := le_top
      have heq : (⊤ : WithTop NNReal) = ↑t := le_antisymm h2 hle
      cases heq
  rw [hEq]
  exact hStop t
