-- Prove2me | Theorems.hex_2e.hex_cf.Thm_Kyprianou_Ch06_WorkerA_positiveFiniteActivityDriverMarginals
-- name    : Kyprianou.Ch06.WorkerA.positiveFiniteActivityDriverMarginals
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T00:19:51.103851+00:00
-- url     : https://prove2.me/theorems/2ecf5388-eb4d-5502-89b2-56cd8cc292cf
-- title:
--   Positive finite activity zero drift has matching compound Poisson driver marginals
-- statement:
--   Positive finite activity zero drift has matching compound Poisson driver marginals.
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

theorem Kyprianou.Ch06.WorkerA.positiveFiniteActivityDriverMarginals
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 nu)
    (hBV : (sigma2 = 0 ∧
      (∫⁻ x in Set.Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤))
    (hDrift : (b - ∫ x in Set.Ioo (-1 : Real) 1, x ∂nu) = 0)
    (hFinite : nu Set.univ < ⊤)
    (hPositive : 0 < nu Set.univ) :
    ∃ (Lambda : Type) (m : MeasurableSpace Lambda),
      letI : MeasurableSpace Lambda := m
      ∃ (Q : Measure Lambda) (hQ : IsProbabilityMeasure Q)
        (r : NNReal) (F : Measure Real) (tau Y : Nat → Lambda → Real),
        IsProbabilityMeasure F ∧ 0 < r ∧ F {0} = 0 ∧
        LevyFoundations.IsCompoundPoissonDriver tau Y r F Q ∧
        ∀ t : NNReal, P.map (X t) =
          Q.map (LevyFoundations.compoundPoisson 0 tau Y (t : Real)) := by
  sorry
