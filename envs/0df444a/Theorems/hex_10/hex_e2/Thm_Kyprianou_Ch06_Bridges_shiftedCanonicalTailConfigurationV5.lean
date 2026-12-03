-- Prove2me | Theorems.hex_10.hex_e2.Thm_Kyprianou_Ch06_Bridges_shiftedCanonicalTailConfigurationV5
-- name    : Kyprianou.Ch06.Bridges.shiftedCanonicalTailConfigurationV5
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T19:34:04.267452+00:00
-- url     : https://prove2.me/theorems/10e2957e-3b13-5401-af88-6d07cd1458f4
-- title:
--   Kyprianou.Ch06.Bridges.shiftedCanonicalTailConfigurationV5
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch06.Bridges.shiftedCanonicalTailConfigurationV5 from oversized parent candidate b5eaca3cb30ed53aa3761e2fe6b671935289b44338fb84b85f041e7059e161bd.
-- source:
--   candidate-decomposition:f54a6bb6-64b6-56e6-b2cf-0f26dbb553b7:b5eaca3cb30ed53aa3761e2fe6b671935289b44338fb84b85f041e7059e161bd

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.Analysis.SpecificLimits.Basic
import Definitions.hex_45.hex_d0.Def_Kyprianou_Ch06_Bridges_canonicalStateFromTripleV3
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

namespace Kyprianou.Ch06.Bridges
theorem shiftedCanonicalTailConfigurationV5
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hRegular : ∀ᵐ w ∂P,
      Continuous (fun t : NNReal => L t w) ∧ L 0 w = 0)
    (hMesh : ∀ s : NNReal, ∀ᵐ w ∂P,
      Tendsto (fun n : Nat => excursionInverseClockV2 L
        (s + 1 / ((n : NNReal) + 1)) w) atTop
        (nhds (excursionInverseClockV2 L s w)))
    (s : NNReal) :
    ∀ᵐ w ∂P, excursionInverseClockV2 L s w ≠ ⊤ →
      (canonicalStateFromTripleV3
        (ShiftedLocalTimeTriple X L (excursionInverseClockV2 L s) w)).2.2 =
      (((preterminalExcursionConfigurationV2 X L w).restrict
        {a : NNReal × ExcursionMarkV2 | s < a.1}).map
          (fun a => (a.1 - s, a.2))) := by sorry
end Kyprianou.Ch06.Bridges
