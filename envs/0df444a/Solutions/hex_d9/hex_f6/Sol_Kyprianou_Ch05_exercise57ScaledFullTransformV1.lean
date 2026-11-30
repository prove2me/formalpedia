-- Prove2me | solution 1 for Kyprianou.Ch05.exercise57ScaledFullTransformV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T19:14:00.028242+00:00
-- url     : https://prove2.me/submissions/6fa568a0-8a43-465f-8146-0684726916c7

import Theorems.hex_3b.hex_5e.Thm_Kyprianou_Ch05_exercise57UnscaledFullTransformV1
import Theorems.hex_f2.hex_d9.Thm_Kyprianou_Ch05_positiveBarrierExponentialDilationV1
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch05

open Set
/-- Scale the full transform by changing the positive barrier variable. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * Phi theta))
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hLeft : IsLeftLimitVersion P Y Yleft) :
(∀ beta gamma q t : Real,
      0 ≤ beta → 0 ≤ gamma → gamma < q → 0 < t →
      (∫ x in Set.Ioi (0 : Real),
        Real.exp (-q*x) *
          jointFirstPassageMoment P Y Yleft death (beta/t) (gamma/t) (t*x)
          false ∂volume) =
        (Phi (q/t) - Phi (gamma/t)) /
          ((q-gamma) * Phi ((q+beta)/t))) := by
  intro beta gamma q t hb hg hq ht
  rw [positiveBarrierExponentialDilationV1
    (fun x => jointFirstPassageMoment P Y Yleft death (beta/t) (gamma/t) x false) q t ht,
    exercise57UnscaledFullTransformV1 P Y Yleft death d Pi Phi U hKilled hTriplet
      hLaplaceLaw hLeft hPotential (q/t) (beta/t) (gamma/t)
      (div_nonneg hb ht.le) (div_nonneg hg ht.le) (div_lt_div_of_pos_right hq ht)]
  rw [← add_div,← sub_div]
  by_cases h : Phi ((q+beta)/t) = 0
  · simp [h]
  · field_simp [ht.ne',h,(sub_pos.mpr hq).ne'] <;> ring
