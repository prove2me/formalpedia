-- Prove2me | solution 1 for levy_foundations_levyLocalCharExponent_continuousOn
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-04T14:19:00.764208+00:00
-- url     : https://prove2.me/submissions/b9aede87-4732-4201-9c35-eae522915c6b

import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
import Definitions.hex_dd.hex_fc.Def_levy_foundations_localLogGoodDomain
import Definitions.hex_72.hex_e9.Def_levy_foundations_localLogExponent
import Definitions.hex_ce.hex_41.Def_levy_foundations_levyGoodDomain
import Definitions.hex_87.hex_a4.Def_levy_foundations_levyLocalCharExponent
import Theorems.hex_23.hex_0c.Thm_levy_foundations_localLog_continuousOn_exponent

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Filter Topology
open scoped NNReal

/-! Continuity of the marginal characteristic function gives local-log continuity. -/
theorem solution
    {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableAdd₂ E]
    {X : ℝ≥0 → Ω → E} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h : LevyFoundations.IsLevyProcess X μ)
    (hX : ∀ t, Measurable (X t)) :
    ContinuousOn (LevyFoundations.levyLocalCharExponent h hX)
      (LevyFoundations.levyGoodDomain h hX) := by
  haveI : IsFiniteMeasure (μ.map (X 1)) := Measure.isFiniteMeasure_map μ (X 1)
  exact levy_foundations_localLog_continuousOn_exponent
    (φ := fun ξ => charFun (μ.map (X 1)) ξ)
    (MeasureTheory.continuous_charFun)
