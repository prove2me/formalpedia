-- Prove2me | solution 1 for Kyprianou.Ch05.unkilledPassageAlmostSureInfiniteV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:55:48.018485+00:00
-- url     : https://prove2.me/submissions/f1a24b10-8739-47d3-89a5-9daf2d907ab3

import Theorems.hex_38.hex_46.Thm_Kyprianou_Ch05_creepingPhiPositiveOfInfiniteActivityV1
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Theorems.hex_92.hex_12.Thm_Kyprianou_Ch05_subordinatorLaplaceNatPowV1
import Theorems.hex_14.hex_3e.Thm_Kyprianou_Ch05_finitePassageGeometricBoundV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- For zero killing and infinite activity the unit-time Laplace transform is strictly below one. The geometric passage bound then implies almost-sure finite passage without any moment assumption. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta d : ℝ) (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : ℝ), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : ℝ) * (Phi theta - eta)))
    (hInfinite : Pi (Ioi (0 : ℝ)) = ⊤)
    (U : ℝ → Measure ℝ) (hPotential : IsKilledPotentialFamily P Y death U)
    (heta : eta = 0) (x : ℝ) :
    ∀ᵐ w ∂P, PassageFinite Y death x w := by
  subst eta
  let g : ENNReal := ∫⁻ w, ENNReal.ofReal (Real.exp (-Y 1 w)) ∂P
  have hn : ∀ᵐ w ∂P, 0 ≤ Y 1 w := by
    filter_upwards [hKilled.1.2] with w hw
    simpa [congrFun hKilled.1.1.start_zero w] using hw (bot_le : (0 : NNReal) ≤ 1)
  have hm := Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P Y hKilled.1.1 1
  have hi : Integrable (fun w => Real.exp (-Y 1 w)) P := by
    apply (integrable_const (1 : ℝ)).mono' (Real.measurable_exp.comp_aemeasurable hm.neg).aestronglyMeasurable
    filter_upwards [hn] with w hw
    change ‖Real.exp (-Y 1 w)‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le,← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr hw)
  have hg1 : g = ENNReal.ofReal (Real.exp (-Phi 1)) := by
    rw [show g = ∫⁻ w, ENNReal.ofReal (Real.exp (-Y 1 w)) ∂P from rfl,
      ← ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall fun w => (Real.exp_pos _).le)]
    simpa using congrArg ENNReal.ofReal (hLaplaceLaw 1 1 zero_le_one)
  have hp := creepingPhiPositiveOfInfiniteActivityV1 P Y death 0 d Pi Phi
    hKilled hTriplet hLaplaceLaw hInfinite
  have hg : g < 1 := by
    rw [hg1,← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
      (by simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr hp))
  have hb (n : Nat) (hn : 0 < n) :
      P {w | ¬ PassageFinite Y death x w} * ENNReal.ofReal (Real.exp (-x)) ≤ g ^ n := by
    simpa only [g, ← subordinatorLaplaceNatPowV1 P Y death hKilled n] using
      finitePassageGeometricBoundV1 P Y death hKilled x n hn
  have hl := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hg
  have hz : P {w | ¬ PassageFinite Y death x w} * ENNReal.ofReal (Real.exp (-x)) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hl
      (eventually_atTop.2 ⟨1, fun n hn => hb n (by omega)⟩)
  exact ae_iff.mpr ((mul_eq_zero.mp (le_antisymm hz bot_le)).resolve_right (by positivity))
