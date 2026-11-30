-- Prove2me | solution 1 for Kyprianou.Ch07.undefinedMeanEricksonLevyTrichotomyV2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T05:21:57.642504+00:00
-- url     : https://prove2.me/submissions/d9183b6e-96f6-49bd-8b4c-8ab4ba7b2578
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_e8.hex_a5.Thm_Kyprianou_Ch07_iidEricksonDivergentPositiveRatioUpper
import Theorems.hex_84.hex_7e.Thm_Kyprianou_Ch07_iidEricksonFinitePositiveRatioDown
import Theorems.hex_5a.hex_1a.Thm_Kyprianou_Ch07_levyEricksonTransferFromIIDCriteria
import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_a9.hex_ac.Def_Kyprianou_Ch07_DriftOscillationObservables
import Definitions.hex_ec.hex_58.Def_Kyprianou_Ch07_LevyMeanAndTailTests
import Definitions.hex_0e.hex_b8.Def_Kyprianou_Ch07_LevyTailTestsV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch07

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hUndefined : HasUndefinedLevyMean P X) :
    (negativeDriftTailTestV2 Pi < ⊤ → DriftsToNegInfinity P X) ∧
    (positiveDriftTailTestV2 Pi < ⊤ → DriftsToPosInfinity P X) ∧
    (negativeDriftTailTestV2 Pi = ⊤ → positiveDriftTailTestV2 Pi = ⊤ →
      OscillatesAtInfinity P X) := by
  exact Kyprianou.Ch07.levyEricksonTransferFromIIDCriteria P X b sigma2 Pi hX hTriplet
    hUndefined Kyprianou.Ch07.iidEricksonDivergentPositiveRatioUpper
    Kyprianou.Ch07.iidEricksonFinitePositiveRatioDown
