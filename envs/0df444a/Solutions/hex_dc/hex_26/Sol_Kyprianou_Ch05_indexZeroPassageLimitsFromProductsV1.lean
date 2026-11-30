-- Prove2me | solution 1 for Kyprianou.Ch05.indexZeroPassageLimitsFromProductsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:51:08.653288+00:00
-- url     : https://prove2.me/submissions/73723128-e825-493a-871a-42f321fdfd1e

import Theorems.hex_1d.hex_c0.Thm_Kyprianou_Ch05_indexZeroPassageBadEventBoundsV1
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
/-- Index zero passage limits from the potential-tail product limits. -/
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
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (l : Filter Real) (hp : ∀ᶠ x in l, 0 < x)
    (hprod : ∀ a m : Real, 0 < a → 0 < m →
      Tendsto (fun x : Real => ((U 0) (Set.Icc 0 (a*x))).toReal *
        (Pi (Set.Ioi ((1+m)*x))).toReal) l (nhds 1)) :
    (∀ epsilon : Real, 0 < epsilon →
      Tendsto (fun x : Real => (P {w : Omega | PassageFinite Y death x w ∧
        Yleft (passageFiniteTime Y death x w) w / x > epsilon}).toReal) l (nhds 0)) ∧
    (∀ M : Real, 0 < M →
      Tendsto (fun x : Real => (P {w : Omega | PassageFinite Y death x w ∧
        passageOvershoot Y death x w / x ≤ M}).toReal) l (nhds 0)) := by
  constructor
  · intro epsilon he
    let a := min epsilon 1
    have ha : 0 < a := lt_min he zero_lt_one
    have ha1 : a ≤ 1 := min_le_right _ _
    have h := hprod a 1 ha zero_lt_one
    have hc : Tendsto (fun _ : Real => (1 : Real)) l (nhds 1) := tendsto_const_nhds
    have hlim := hc.sub h
    rw [sub_self] at hlim
    apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) _ hlim
    filter_upwards [hp] with x hx
    have hb := indexZeroPassageBadEventBoundsV1 P Y Yleft death d Pi Phi U
      hKilled hTriplet hLaplaceLaw hPotential hLeft x a 1 hx ha.le ha1 zero_lt_one
    apply le_trans _ hb.1
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    intro w hw
    exact ⟨hw.1, lt_of_le_of_lt (min_le_left epsilon 1) hw.2⟩
  · intro M hM
    have h := hprod 1 M zero_lt_one hM
    have hc : Tendsto (fun _ : Real => (1 : Real)) l (nhds 1) := tendsto_const_nhds
    have hlim := hc.sub h
    rw [sub_self] at hlim
    apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) _ hlim
    filter_upwards [hp] with x hx
    exact (indexZeroPassageBadEventBoundsV1 P Y Yleft death d Pi Phi U
      hKilled hTriplet hLaplaceLaw hPotential hLeft x 1 M hx zero_le_one le_rfl hM).2
