-- Prove2me | Theorems.hex_03.hex_d8.Thm_Kyprianou_Ch07_pureJumpNoncreepingVigonCollapsedTailGapV1
-- name    : Kyprianou.Ch07.pureJumpNoncreepingVigonCollapsedTailGapV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T07:44:31.484641+00:00
-- url     : https://prove2.me/theorems/03d82d0e-e83b-52d1-a25b-514b63a28390
-- title:
--   Kyprianou.Ch07.pureJumpNoncreepingVigonCollapsedTailGapV1
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch07.pureJumpNoncreepingVigonCollapsedTailGapV1 from oversized parent candidate 1b748c02a53682c499787b5c2ec22fd2d6118bd5097279fbff7edb6aa62e69f5.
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

theorem Kyprianou.Ch07.pureJumpNoncreepingVigonCollapsedTailGapV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hGaussianZero : sigma2 = 0)
    (hUnboundedVariation : ¬ ((∫⁻ x : ℝ in {x | |x| < 1},
      ENNReal.ofReal |x| ∂Pi) < ⊤))
    (hPositive : (∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal t ∂Pi) = ⊤)
    (hNoCreep : ¬ (0 < Kyprianou.Ch05.creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1)) :
    ∃ (c K : NNReal), 0 < c ∧ ∀ e : ℝ, 0 < e → e ≤ 1 →
      (c : ENNReal) ≤
        (∫⁻ t : ℝ in Ioc 0 e, ENNReal.ofReal (t^2) / (∫⁻ z : ℝ in Ico (-1) 0, ENNReal.ofReal ((-z) * min (-z) t) ∂Pi) ∂Pi) +
        ENNReal.ofReal e * ((∫⁻ t : ℝ in Ioc e 1, ENNReal.ofReal t ∂Pi) +
          (K : ENNReal)) /
        (∫⁻ z : ℝ in Ico (-1) 0, ENNReal.ofReal ((-z) * min (-z) e) ∂Pi) := by sorry
