-- Prove2me | Theorems.hex_1c.hex_4d.Thm_Noba2021_Bridges_rawLevyProcessCompletionTransfer
-- name    : Noba2021.Bridges.rawLevyProcessCompletionTransfer
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:31:00.252941+00:00
-- url     : https://prove2.me/theorems/1c4d0e39-7061-5788-8461-c3d1f4622e63
-- title:
--   Completion preserves the measurable source Lévy law
-- statement:
--   Pass all measurable marginals, independent increment count probabilities, and almost-sure càdlàg behavior to the completed measure.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.rawLevyProcessCompletionTransfer {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X) :
    let Xc : ℝ≥0 → NullMeasurableSpace Ω P → ℝ := X
    Kyprianou.Ch06.IsRealLevyProcess P.completion Xc ∧
      ∀ t : ℝ≥0, P.completion.map (Xc t)=P.map (X t) := by sorry
