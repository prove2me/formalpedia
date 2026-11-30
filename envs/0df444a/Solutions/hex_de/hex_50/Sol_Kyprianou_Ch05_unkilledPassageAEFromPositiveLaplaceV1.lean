-- Prove2me | solution 1 for Kyprianou.Ch05.unkilledPassageAEFromPositiveLaplaceV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:02:28.115548+00:00
-- url     : https://prove2.me/submissions/cd22e3fd-c066-476f-ac53-cca61d8a10d9

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Theorems.hex_96.hex_36.Thm_Kyprianou_Ch05_levyCoordinateMeasurableCompletion
import Theorems.hex_92.hex_12.Thm_Kyprianou_Ch05_subordinatorLaplaceNatPowV1
import Theorems.hex_14.hex_3e.Thm_Kyprianou_Ch05_finitePassageGeometricBoundV1
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch05
/-- Positive Laplace exponent forces finite passage almost surely. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (Phi : Real → Real) (hKilled : IsKilledSubordinator P Y death 0)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hPhi : 0 < Phi 1) (x : Real) :
    ∀ᵐ w ∂P, PassageFinite Y death x w := by
  let g : ENNReal := ∫⁻ w, ENNReal.ofReal (Real.exp (-Y 1 w)) ∂P
  have hc : NullMeasurable (Y 1) P :=
    levyCoordinateMeasurableCompletion P Y hKilled.1.1 1
  have hm : AEStronglyMeasurable (fun w => Real.exp (-Y 1 w)) P :=
    (Real.continuous_exp.measurable.comp_aemeasurable hc.aemeasurable.neg).aestronglyMeasurable
  have hn : ∀ᵐ w ∂P, 0 ≤ Y 1 w := by
    filter_upwards [hKilled.1.2] with w hw
    simpa [hKilled.1.1.start_zero] using hw (show (0 : NNReal) ≤ 1 by norm_num)
  have hi : Integrable (fun w => Real.exp (-Y 1 w)) P := by
    refine (integrable_const (1 : Real)).mono' hm ?_
    filter_upwards [hn] with w hw
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)
  have hg : g < 1 := by
    dsimp [g]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall
      (fun w => (Real.exp_pos _).le))]
    have h := hLaplaceLaw 1 1 zero_le_one
    simp only [neg_one_mul, NNReal.coe_one, one_mul] at h
    rw [h]
    exact ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hPhi))
  have hb (n : Nat) (hn : 0 < n) :
      P {w | ¬ PassageFinite Y death x w} * ENNReal.ofReal (Real.exp (-x)) ≤ g ^ n := by
    simpa only [g, ← subordinatorLaplaceNatPowV1 P Y death hKilled n] using
      finitePassageGeometricBoundV1 P Y death hKilled x n hn
  have hl := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hg
  have hz : P {w | ¬ PassageFinite Y death x w} * ENNReal.ofReal (Real.exp (-x)) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hl
      (eventually_atTop.2 ⟨1, fun n hn => hb n (by omega)⟩)
  exact ae_iff.mpr ((mul_eq_zero.mp (le_antisymm hz bot_le)).resolve_right (by positivity))
