-- Prove2me | solution 1 for Kyprianou.Ch05.stablePositivePassageMassOneV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:20:50.289956+00:00
-- url     : https://prove2.me/submissions/792cd4de-38ba-4f50-9110-b0ef9f3b8473

import Theorems.hex_fc.hex_56.Thm_Kyprianou_Ch05_killedJointPassageKernel
import Theorems.hex_9f.hex_45.Thm_Kyprianou_Ch05_exercise56_stableLevyDensity
import Theorems.hex_f6.hex_f0.Thm_Kyprianou_Ch05_exercise56_stablePotentialDensity
import Theorems.hex_f3.hex_06.Thm_Kyprianou_Ch05_stablePassageKernelDensityV1
import Theorems.hex_99.hex_3e.Thm_Kyprianou_Ch05_stablePassageDensityMassV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

/-- Stable passage event with positive overshoot and undershoot has mass one. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (U : Real → Measure Real)
    (alpha : Real) (hAlpha : 0 < alpha ∧ alpha < 1)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * Phi theta))
    (hStablePhi : ∀ theta : Real, 0 ≤ theta → Phi theta = theta ^ alpha)
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (x : Real) (hx : 0 < x) :
    positiveJointPassageLaw P Y Yleft death x (Ioi 0) (Ioc 0 x) = 1 := by
  have hPi := exercise56_stableLevyDensity P Y Yleft death d Pi Phi U alpha
    hAlpha hKilled hTriplet hLaplaceLaw hStablePhi hPotential hLeft
  have hU := exercise56_stablePotentialDensity P Y Yleft death d Pi Phi U alpha
    hAlpha hKilled hTriplet hLaplaceLaw hStablePhi hPotential hLeft
  have hB : Ioc (0 : Real) x ⊆ Icc 0 x := fun _ h => ⟨h.1.le, h.2⟩
  rw [killedJointPassageKernel P Y Yleft death 0 d Pi Phi hKilled hTriplet
    (by simpa only [sub_zero] using hLaplaceLaw) hLeft U hPotential
    x hx _ _ measurableSet_Ioi measurableSet_Ioc (Subset.rfl) hB,
    hU, hPi, stablePassageKernelDensityV1 alpha x hAlpha.1 hAlpha.2 hx
      _ _ measurableSet_Ioi measurableSet_Ioc (Subset.rfl) (Subset.rfl)]
  exact stablePassageDensityMassV1 alpha x hAlpha.1 hAlpha.2 hx
