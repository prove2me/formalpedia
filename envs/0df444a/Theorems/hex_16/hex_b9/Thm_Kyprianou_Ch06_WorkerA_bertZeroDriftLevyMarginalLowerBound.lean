-- Prove2me | Theorems.hex_16.hex_b9.Thm_Kyprianou_Ch06_WorkerA_bertZeroDriftLevyMarginalLowerBound
-- name    : Kyprianou.Ch06.WorkerA.bertZeroDriftLevyMarginalLowerBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:37:43.752115+00:00
-- url     : https://prove2.me/theorems/16b907e9-8ff1-501e-9b37-fa6f2ce212cb
-- title:
--   Zero physical drift bounded variation Lévy marginal lower probability bound
-- statement:
--   A zero physical drift bounded variation Lévy process has positive marginal probability at least the positive large-jump Poisson probability times one minus the negative capped moment divided by the negative cutoff, for a strictly positive margin.
-- source:
--   Maller (2018), specialised necessity proof.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertZeroDriftLevyMarginalLowerBound {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 nu)
    (hBV : sigma2 = 0 ∧ (∫⁻ x in Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤)
    (hDrift : b - ∫ x in Ioo (-1 : Real) 1, x ∂nu = 0)
    (t : NNReal) (a c : Real) (ha : 0 < a) (hc : 0 < c) (hca : c < a) :
    let U := nu.restrict (Ioi (0 : Real))
    let V := (nu.restrict (Iio (0 : Real))).map (fun x : Real => -x)
    (1-Real.exp (-(t : Real)*U.real (Ici a))) *
      (1-(t : Real)*(∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min c u) ∂V).toReal / c) ≤
      P.real {w | 0 < X t w} := by
  sorry
