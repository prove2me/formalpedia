-- Prove2me | solution 1 for Kyprianou.Ch05.regularVariationTailLimitAtInfinity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T15:57:25.507731+00:00
-- url     : https://prove2.me/submissions/6df1ecae-2d26-4538-b655-d4fe6ac80de3

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
import Theorems.hex_74.hex_e7.Thm_Kyprianou_Ch05_tailLaplaceAsymptotics
import Theorems.hex_56.hex_08.Thm_Kyprianou_Ch05_tailScalingLimits
import Theorems.hex_70.hex_0b.Thm_Kyprianou_Ch05_levyTailDensityMeasurableFiniteLaplace
import Theorems.hex_78.hex_04.Thm_Kyprianou_Ch05_karamataTauberianZeroV2
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch05 Set

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (U : Real → Measure Real)
    (hPotential : IsKilledPotentialFamily P Y death U)
    (alpha : Real) (hAlpha : 0 ≤ alpha ∧ alpha ≤ 1)
    (hRV : RegularlyVaryingAtInfinity Phi alpha) (halt : alpha < 1) :
  (∀ lambda : Real, 0 < lambda →
          Tendsto
            (fun x : Real =>
              (Pi (Set.Ioi (lambda*x))).toReal / Phi (1 / x))
            (nhdsWithin (0 : Real) (Set.Ioi 0))
            (nhds (lambda ^ (-alpha) / Real.Gamma (1-alpha)))) := by
  obtain ⟨L,hL,hPhi,hMono,hMono0,hSup,hLap⟩ :=
    (tailLaplaceAsymptotics P Y death d Pi Phi hKilled hTriplet
      hLaplaceLaw U hPotential alpha hAlpha halt).2 hRV
  let u : Real → Real := fun x => (Pi (Ioi x)).toReal
  let V : Measure Real := ((volume : Measure Real).restrict (Ici 0)).withDensity
    (fun x => ENNReal.ofReal (u x))
  have hdata := levyTailDensityMeasurableFiniteLaplace d Pi Phi hTriplet
  have hf : ∃ s : Real, 0 < s ∧ positiveLaplace V s < ⊤ :=
    ⟨1, by norm_num, lt_top_iff_ne_top.mpr (hdata.2 1 (by norm_num))⟩
  have hd := ((karamataTauberianZeroV2 V L (1-alpha) hL
    (by linarith) hSup hf).2 (by linarith) u rfl hdata.1
    (fun x _ => ENNReal.toReal_nonneg) hMono0).mp hLap
  exact (tailScalingLimits Pi Phi L alpha halt hPhi).2 hL hd
