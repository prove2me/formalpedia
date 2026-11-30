-- Prove2me | solution 1 for Kyprianou.Ch05.unkilledFinitePassageUnscaledPairAEV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T19:13:28.29907+00:00
-- url     : https://prove2.me/submissions/2466e2f4-8406-4236-90ab-9ed352be3535

import Theorems.hex_72.hex_c8.Thm_Kyprianou_Ch05_unkilledFinitePassagePairAEMeasurableV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- The unscaled passage marks are almost everywhere measurable. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0) (hLeft : IsLeftLimitVersion P Y Yleft)
    (x : Real) (hx : 0 < x) (hfin : ∀ᵐ w ∂P, PassageFinite Y death x w) :
    AEMeasurable (fun w : Omega => (passageOvershoot Y death x w,
      passageUndershoot Y Yleft death x w)) P := by
  have hm := unkilledFinitePassagePairAEMeasurableV1 P Y Yleft death hKilled hLeft x hx hfin
  apply ((by fun_prop : Measurable (fun p : Real × Real => (p.1*x,p.2*x))).comp_aemeasurable hm).congr
  exact Eventually.of_forall fun w => by
    simp only [Function.comp_apply,div_mul_cancel₀ _ hx.ne']
