-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.finiteActivityPositiveMeasureCP
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T00:21:05.571329+00:00
-- url     : https://prove2.me/submissions/4c2af39b-d7fd-4a87-938d-cdeb7214a9f6

import Theorems.hex_2e.hex_cf.Thm_Kyprianou_Ch06_WorkerA_positiveFiniteActivityDriverMarginals
import Theorems.hex_20.hex_52.Thm_Kyprianou_Ch06_WorkerA_driverMarginalsToSameSpaceCP
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_b8.hex_7a.Def_levy_foundations_isCompoundPoissonDriver
import Definitions.hex_6c.hex_2f.Def_levy_foundations_compoundPoisson
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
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
    Kyprianou.Ch06.IsCompoundPoissonProcess P X := by
  obtain ⟨Lambda,m,Q,hQ,r,F,tau,Y,hF,hr,hzero,hd,hm⟩ :=
    Kyprianou.Ch06.WorkerA.positiveFiniteActivityDriverMarginals P X hX b sigma2 nu
      hTriplet hBV hDrift hFinite hPositive
  letI : MeasurableSpace Lambda := m
  letI : IsProbabilityMeasure Q := hQ
  letI : IsProbabilityMeasure F := hF
  exact Kyprianou.Ch06.WorkerA.driverMarginalsToSameSpaceCP P Q X hX r F tau Y hr hzero hd hm
