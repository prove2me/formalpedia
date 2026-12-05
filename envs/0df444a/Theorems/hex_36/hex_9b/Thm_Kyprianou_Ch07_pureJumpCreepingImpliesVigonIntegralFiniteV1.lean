-- Prove2me | Theorems.hex_36.hex_9b.Thm_Kyprianou_Ch07_pureJumpCreepingImpliesVigonIntegralFiniteV1
-- name    : Kyprianou.Ch07.pureJumpCreepingImpliesVigonIntegralFiniteV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T07:44:31.118915+00:00
-- url     : https://prove2.me/theorems/369b8a4d-841b-504a-8498-85706332bf7b
-- title:
--   Kyprianou.Ch07.pureJumpCreepingImpliesVigonIntegralFiniteV1
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch07.pureJumpCreepingImpliesVigonIntegralFiniteV1 from oversized parent candidate 1b748c02a53682c499787b5c2ec22fd2d6118bd5097279fbff7edb6aa62e69f5.
-- source:
--   candidate-decomposition:77fccd88-3c17-5283-af23-d61b10695f5b:1b748c02a53682c499787b5c2ec22fd2d6118bd5097279fbff7edb6aa62e69f5

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.pureJumpCreepingImpliesVigonIntegralFiniteV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hGaussianZero : sigma2 = 0)
    (hUnboundedVariation : ¬ ((∫⁻ x : ℝ in {x | |x| < 1},
      ENNReal.ofReal |x| ∂Pi) < ⊤)) :
    (0 < Kyprianou.Ch05.creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1) → (∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal (t^2) / (∫⁻ z : ℝ in Ico (-1) 0, ENNReal.ofReal ((-z) * min (-z) t) ∂Pi) ∂Pi) < ⊤ := by sorry
