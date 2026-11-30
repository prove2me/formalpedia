-- Prove2me | solution 1 for Kyprianou.Ch05.exercise57IndexZeroLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:49:15.56812+00:00
-- url     : https://prove2.me/submissions/709ea49d-3aaa-4a14-bf48-7123913d0203

import Theorems.hex_dc.hex_26.Thm_Kyprianou_Ch05_indexZeroPassageLimitsFromProductsV1
import Theorems.hex_25.hex_a1.Thm_Kyprianou_Ch05_indexZeroPotentialTailProductLimitV1
import Theorems.hex_b5.hex_53.Thm_Kyprianou_Ch05_regularVariationPotentialAndTailLimits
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
/-- Apply Lemma 5.17 at index zero and squeeze the adverse events. -/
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
(∀ atZero : Bool,
      (if atZero then RegularlyVaryingAtZero Phi 0
       else RegularlyVaryingAtInfinity Phi 0) →
      (∀ epsilon : Real, 0 < epsilon →
        Tendsto
          (fun x : Real =>
            (P {omega : Omega |
              PassageFinite Y death x omega ∧
              Yleft (passageFiniteTime Y death x omega) omega / x >
                epsilon}).toReal)
          (if atZero then atTop else nhdsWithin (0 : Real) (Set.Ioi 0))
          (nhds 0)) ∧
      (∀ M : Real, 0 < M →
        Tendsto
          (fun x : Real =>
            (P {omega : Omega |
              PassageFinite Y death x omega ∧
              passageOvershoot Y death x omega / x ≤ M}).toReal)
          (if atZero then atTop else nhdsWithin (0 : Real) (Set.Ioi 0))
          (nhds 0))) := by
  intro atZero hRV
  have hor : RegularlyVaryingAtZero Phi 0 ∨ RegularlyVaryingAtInfinity Phi 0 := by
    cases atZero
    · exact Or.inr hRV
    · exact Or.inl hRV
  let l : Filter Real := if atZero then atTop else nhdsWithin (0 : Real) (Set.Ioi 0)
  have hp : ∀ᶠ x in l, 0 < x := by
    cases atZero
    · exact self_mem_nhdsWithin
    · exact eventually_gt_atTop 0
  have hPhi : ∀ s : Real, 0 < s → 0 < Phi s := by
    cases atZero
    · exact hRV.1
    · exact hRV.1
  have h16 := regularVariationPotentialAndTailLimits P Y Yleft death d Pi Phi
    hKilled hTriplet hLaplaceLaw hLeft U hPotential 0 ⟨le_rfl,zero_le_one⟩ hor
  have hU (a : Real) (ha : 0 < a) :
      Tendsto (fun x : Real => ((U 0) (Set.Icc 0 (a*x))).toReal * Phi (1/x))
        l (nhds 1) := by
    cases atZero
    · simpa [l,Real.Gamma_one,Real.rpow_zero] using (h16.2 hRV).1 a ha
    · simpa [l,Real.Gamma_one,Real.rpow_zero] using (h16.1 hRV).1 a ha
  have hPi (m : Real) (hm : 0 < m) :
      Tendsto (fun x : Real => (Pi (Set.Ioi ((1+m)*x))).toReal / Phi (1/x))
        l (nhds 1) := by
    have h : 0 < 1+m := by linarith
    cases atZero
    · simpa [l,Real.Gamma_one,Real.rpow_zero] using (h16.2 hRV).2 zero_lt_one (1+m) h
    · simpa [l,Real.Gamma_one,Real.rpow_zero] using (h16.1 hRV).2 zero_lt_one (1+m) h
  exact indexZeroPassageLimitsFromProductsV1 P Y Yleft death d Pi Phi U
    hKilled hTriplet hLaplaceLaw hPotential hLeft l hp
    (fun a m ha hm => indexZeroPotentialTailProductLimitV1 (U 0) Pi Phi l hp hPhi
      a m ha hm (hU a ha) (hPi m hm))
