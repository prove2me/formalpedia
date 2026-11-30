-- Prove2me | Theorems.hex_38.hex_13.Thm_Kyprianou_Ch06_WorkerA_positiveRegularityGaussian
-- name    : Kyprianou.Ch06.WorkerA.positiveRegularityGaussian
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T23:52:03.892314+00:00
-- url     : https://prove2.me/theorems/381360b2-4014-505b-bbfb-b8dbcc291a48
-- title:
--   Positive Gaussian variance implies open positive regularity
-- statement:
--   Positive Gaussian variance implies open positive regularity.
-- source:
--   Kyprianou (2006), Theorem 6.5 and Corollary 6.6.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.positiveRegularityGaussian
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 nu)
    (hGaussian : 0 < sigma2) :
    Kyprianou.Ch06.IsRegularFor P X 0 (Set.Ioi 0) := by
  sorry
