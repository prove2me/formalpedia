-- Prove2me | Theorems.hex_27.hex_9e.Thm_AdaptiveRefresh_Main_RAMImplementation_gapKernel_correct_of_depth
-- name    : AdaptiveRefresh.Main.RAMImplementation.gapKernel_correct_of_depth
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T22:40:55.724855+00:00
-- url     : https://prove2.me/theorems/279ed977-9795-5146-a9ee-0234ab3df94f
-- title:
--   Bounded RAM computation of one geometric skip
-- statement:
--   The geometric skip kernel returns the skip length within a number of steps linear in the table depth and preserves the caller's memory and registers.

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout
open MeasureTheory Filter Set VehicleRoutingSurvey.Routing
open scoped Classical BigOperators ENNReal Topology

theorem AdaptiveRefresh.Main.RAMImplementation.gapKernel_correct_of_depth : ∀ (s : VehicleRoutingSurvey.Routing.ArithmeticState) (length base depth : ℕ) (q u : ℝ),
  s.pc = 0 →
    s.halted = Bool.false →
      s.nr 40 = length →
        s.nr 41 = base →
          s.rr 40 = q →
            s.rr 41 = u →
              (∀ i < depth, 2 ^ i ≤ length) →
                length < 2 ^ depth →
                  q ∈ Set.Icc 0 1 →
                    u ∈ Set.Ico 0 1 →
                      ∃ t ≤ 9 + 18 * depth,
                        have a :=
                          (VehicleRoutingSurvey.Routing.arithmeticStep
                                AdaptiveRefresh.Main.RAMImplementation.gapKernel)^[t]
                            s;
                        AdaptiveRefresh.Main.RAMImplementation.GapInputs a length base q u ∧
                          a.pc = 25 ∧
                            a.nr 42 = AdaptiveRefresh.Main.RAMImplementation.geometricGap q u length ∧
                              AdaptiveRefresh.Main.RAMImplementation.GapFrame base a s := by sorry
