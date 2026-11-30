-- Prove2me | Theorems.hex_2e.hex_58.Thm_Kyprianou_Ch06_WorkerA_finiteActivityZeroDriftCP
-- name    : Kyprianou.Ch06.WorkerA.finiteActivityZeroDriftCP
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T22:40:38.776846+00:00
-- url     : https://prove2.me/theorems/2e587869-b413-5b57-bf71-60dcfcb98355
-- title:
--   Finite Levy measure and zero physical drift give actual compound Poisson representation
-- statement:
--   For a real Levy process with finite Levy measure, zero Gaussian part and zero physical drift, construct an actual same-space compound Poisson count and iid mark representation, including the zero-process case.
-- source:
--   Kyprianou (2006), Theorem 6.5 and Corollary 6.6, pp. 142–144.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.finiteActivityZeroDriftCP
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 nu)
    (hBV : (sigma2 = 0 ∧
      (∫⁻ x in Set.Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤))
    (hDrift : (b - ∫ x in Set.Ioo (-1 : Real) 1, x ∂nu) = 0)
    (hFinite : nu Set.univ < ⊤) :
    Kyprianou.Ch06.IsCompoundPoissonProcess P X := by
  sorry
