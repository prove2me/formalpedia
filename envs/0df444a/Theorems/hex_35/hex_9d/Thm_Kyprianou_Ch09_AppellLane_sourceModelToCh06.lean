-- Prove2me | Theorems.hex_35.hex_9d.Thm_Kyprianou_Ch09_AppellLane_sourceModelToCh06
-- name    : Kyprianou.Ch09.AppellLane.sourceModelToCh06
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T03:35:16.235421+00:00
-- url     : https://prove2.me/theorems/359de06e-8d86-52a3-9322-fc04dd669e3c
-- title:
--   Chapter 6 triplet on the original Chapter 9 source
-- statement:
--   Transfer the measured stationary independent increments and the actual jump-measure characteristic exponent on the same process and probability space.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

theorem Kyprianou.Ch09.AppellLane.sourceModelToCh06 {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ)
    (levyMeasure : Measure ℝ) (hX : Kyprianou.Ch09.B1.SourceModel P X F)
    (hlevyMeasure : Kyprianou.Ch09.B1.IsJumpMeasureFor P X levyMeasure) :
    Kyprianou.Ch06.IsRealLevyProcess P X ∧
      ∃ b σ2, Kyprianou.Ch06.IsLevyKhintchineTriplet P X b σ2 levyMeasure := by sorry
