-- Prove2me | solution 1 for Kyprianou.Ch05.fullWeightedPassageSpatialIntegrableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:30:11.952428+00:00
-- url     : https://prove2.me/submissions/bc73ecc3-afa2-402a-b6e4-57b5f0d78f41

import Theorems.hex_cd.hex_b7.Thm_Kyprianou_Ch05_positiveWeightedPassageSpatialIntegrableV1
import Theorems.hex_dd.hex_d8.Thm_Kyprianou_Ch05_unkilledCreepingLaplaceFromJumpTransformV1
import Theorems.hex_b3.hex_ea.Thm_Kyprianou_Ch05_jointPassageMomentPartitionAlmostEveryBarrierV1
import Theorems.hex_de.hex_50.Thm_Kyprianou_Ch05_unkilledPassageAEFromPositiveLaplaceV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- Integrability follows from the jump and creeping decomposition. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hPotential : IsKilledPotentialFamily P Y death U)
    (h1 : 0 < Phi 1) (q beta gamma : Real) (hq : 0 < q) (hb : 0 ≤ beta) (hg : 0 ≤ gamma) :
    IntegrableOn (fun x => Real.exp (-q*x)*jointFirstPassageMoment P Y Yleft death beta gamma x false) (Ioi 0) := by
  have hF (x : Real) (_ : 0 < x) :=
    unkilledPassageAEFromPositiveLaplaceV1 P Y death Phi hKilled hLaplaceLaw h1 x
  have hJ := positiveWeightedPassageSpatialIntegrableV1 P Y Yleft death d Pi Phi U
    hKilled hTriplet hLaplaceLaw hLeft hPotential h1 q beta gamma hq hb hg
  have hC := (unkilledCreepingLaplaceFromJumpTransformV1 P Y Yleft death d Pi Phi U
    hKilled hTriplet hLaplaceLaw hLeft hPotential h1 (q+beta)
    (add_pos_of_pos_of_nonneg hq hb)).1
  have hA := jointPassageMomentPartitionAlmostEveryBarrierV1 P Y Yleft death
    hKilled hLeft beta gamma hb hg hF
  apply (hJ.add hC).congr
  filter_upwards [hA] with x hx
  change Real.exp (-q*x)*jointFirstPassageMoment P Y Yleft death beta gamma x true +
    Real.exp (-(q+beta)*x)*creepingProbability P Y death x = _
  rw [hx,mul_add,← mul_assoc,← Real.exp_add]
  congr 2
  ring
