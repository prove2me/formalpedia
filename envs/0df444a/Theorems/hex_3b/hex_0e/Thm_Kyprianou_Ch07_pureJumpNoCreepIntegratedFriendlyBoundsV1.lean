-- Prove2me | Theorems.hex_3b.hex_0e.Thm_Kyprianou_Ch07_pureJumpNoCreepIntegratedFriendlyBoundsV1
-- name    : Kyprianou.Ch07.pureJumpNoCreepIntegratedFriendlyBoundsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T08:04:23.504993+00:00
-- url     : https://prove2.me/theorems/3b0eded5-6f19-520e-8f2e-77a5297ac504
-- title:
--   Kyprianou.Ch07.pureJumpNoCreepIntegratedFriendlyBoundsV1
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch07.pureJumpNoCreepIntegratedFriendlyBoundsV1 from oversized parent candidate 306fef6f3189d4c3f59a306f8f221d8f0e7864f321576127cd174d2b3d3e6116.
-- source:
--   candidate-decomposition:3c79284c-68a3-58c0-9ccc-039e7b10432f:306fef6f3189d4c3f59a306f8f221d8f0e7864f321576127cd174d2b3d3e6116

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.pureJumpNoCreepIntegratedFriendlyBoundsV1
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
    (hNoCreep : ¬ (0 < Kyprianou.Ch05.creepingProbability P X
      (fun _ => (⊤ : WithTop NNReal)) 1)) :
    ∃ (muUp muDown : Measure ℝ) (K : NNReal),
      ∀ x : ℝ, 0 < x →
        (∫⁻ u : ℝ in Ioi 0, muUp (Ioi (x+u)) * muDown (Ioi u) ∂volume)
          ≤ (∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal t ∂Pi) + (K : ENNReal) ∧
        (∫⁻ z : ℝ in Ioo (-1) 0, ENNReal.ofReal (-z-x) ∂Pi)
          ≤ (∫⁻ u : ℝ in Ioi 0, muUp (Ioi u) * muDown (Ioi (x+u)) ∂volume) := by sorry
