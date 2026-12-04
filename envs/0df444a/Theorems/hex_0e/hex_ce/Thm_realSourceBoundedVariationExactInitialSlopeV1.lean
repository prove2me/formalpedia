-- Prove2me | Theorems.hex_0e.hex_ce.Thm_realSourceBoundedVariationExactInitialSlopeV1
-- name    : realSourceBoundedVariationExactInitialSlopeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T18:59:00.978425+00:00
-- url     : https://prove2.me/theorems/0ece1000-7588-5ceb-b4ac-f39e1c64231b
-- title:
--   Canonical drift is the initial slope of a real bounded-variation Lévy process
-- statement:
--   For any real Lévy process of bounded variation, the initial path slope equals the canonical drift, without a sign restriction or a non-subordinator assumption.
-- source:
--   Kyprianou (2006), Chapters 4, 6 and 7: bounded variation small-time slope.

import Theorems.hex_6d.hex_eb.Thm_Kyprianou_Ch04_bvPathRepV1
import Theorems.hex_8a.hex_72.Thm_Kyprianou_Ch04_bvCompactPathDerivativeV1
import Theorems.hex_b2.hex_71.Thm_Kyprianou_Ch04_rationalSlopeAtInteriorV1
import Theorems.hex_c8.hex_0d.Thm_Kyprianou_Ch04_stationaryRationalDriftAtOriginV1
import Theorems.hex_43.hex_aa.Thm_Kyprianou_Ch04_rationalRightLimitBridgeV1
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Theorems.hex_56.hex_c9.Thm_Kyprianou_Ch06_Bridges_tripletToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
open MeasureTheory ProbabilityTheory Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology

/-- Complete the general bounded-variation small-time drift limit. -/

theorem realSourceBoundedVariationExactInitialSlopeV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu)
    (hBV : sigma2 = 0 ∧ (∫⁻ x in {x : ℝ | |x| < 1}, ENNReal.ofReal |x| ∂nu) < ⊤) :
    ∀ᵐ w ∂P, Tendsto (fun t : NNReal => X t w / (t : ℝ))
      (nhdsWithin (0 : NNReal) (Ioi 0))
      (nhds (b - ∫ x in {x : ℝ | |x| < 1}, x ∂nu)) := by sorry
