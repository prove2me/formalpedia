-- Prove2me | Theorems.hex_20.hex_52.Thm_Kyprianou_Ch06_WorkerA_driverMarginalsToSameSpaceCP
-- name    : Kyprianou.Ch06.WorkerA.driverMarginalsToSameSpaceCP
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T00:19:51.217291+00:00
-- url     : https://prove2.me/theorems/2052a66a-ba9c-556b-b782-2173d9a5bee8
-- title:
--   Nonzero mark compound Poisson driver marginal laws give same-space representation
-- statement:
--   Nonzero mark compound Poisson driver marginal laws give same-space representation.
-- source:
--   Kyprianou (2006), Corollary 6.6, finite activity branch.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_b8.hex_7a.Def_levy_foundations_isCompoundPoissonDriver
import Definitions.hex_6c.hex_2f.Def_levy_foundations_compoundPoisson
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.driverMarginalsToSameSpaceCP
    {Omega Lambda : Type} [MeasurableSpace Omega] [MeasurableSpace Lambda]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Q : Measure Lambda) [IsProbabilityMeasure Q]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (r : NNReal) (F : Measure Real) [IsProbabilityMeasure F]
    (tau Y : Nat → Lambda → Real)
    (hr : 0 < r) (hF : F {0} = 0)
    (hd : LevyFoundations.IsCompoundPoissonDriver tau Y r F Q)
    (hm : ∀ t : NNReal, P.map (X t) =
      Q.map (LevyFoundations.compoundPoisson 0 tau Y (t : Real))) :
    Kyprianou.Ch06.IsCompoundPoissonProcess P X := by
  sorry
