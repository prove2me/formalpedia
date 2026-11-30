-- Prove2me | Theorems.hex_36.hex_70.Thm_Kyprianou_Ch05_levyNullRangeAtomlessZeroPolarV1
-- name    : Kyprianou.Ch05.levyNullRangeAtomlessZeroPolarV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T23:58:43.928193+00:00
-- url     : https://prove2.me/theorems/3670fd43-e674-44bd-aff5-abc998196e40
-- title:
--   Zero polarity for atomless Lévy processes with null closed ranges
-- statement:
--   The origin is polar for a Lévy process having atomless fixed-time laws and almost surely Lebesgue-null closed compact-time ranges. Prove using the discounted return payoff cluster contradiction.
-- source:
--   Bretagnolle (1971), Theorem 3; Kyprianou (2006), Exercise 5.9

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.levyNullRangeAtomlessZeroPolarV1
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hAtom : ∀ t : ℝ≥0, 0 < t → ∀ x : ℝ, P {ω | X t ω = x} = 0)
    (hRange : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      volume (closure ((fun t => X t ω) '' Icc 0 T)) = 0) :
    P {ω | ∃ t : ℝ≥0, 0 < t ∧ X t ω = 0} = 0 := by sorry
