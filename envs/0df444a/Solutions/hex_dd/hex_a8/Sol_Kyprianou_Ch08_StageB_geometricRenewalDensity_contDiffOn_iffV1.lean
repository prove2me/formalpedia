-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.geometricRenewalDensity_contDiffOn_iffV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:44:07.071808+00:00
-- url     : https://prove2.me/submissions/3ad1e931-a2f0-478d-82a7-48eb01f88251

import Definitions.hex_f7.hex_37.Def_Kyprianou_Ch08_CausalSmoothnessOperators_v1
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Theorems.hex_1e.hex_5b.Thm_Kyprianou_Ch08_StageB_causalConvolutionEquation_localGainV1

open MeasureTheory Set Filter Function Metric Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology ContDiff Convolution
set_option autoImplicit false

private theorem causalConvolutionEquation_localContDiffV1
    (H f u : ℝ → ℝ) (n : ℕ)
    (hHm : Measurable H) (hH : Integrable H volume) (hu : Integrable u volume)
    (hHz : ∀ t ≤ 0, H t = 0) (huz : ∀ t ≤ 0, u t = 0)
    (hHmass : (∫ t : ℝ, ‖H t‖) < 1)
    (hHreg : ContDiffOn ℝ n H (Ioi (0 : ℝ)))
    (hFreg : ContDiffOn ℝ n f (Ioi (0 : ℝ)))
    (hUc : ContinuousOn u (Ioi (0 : ℝ)))
    (hBV : BoundedVariationOn (fun t : ℝ => t * H t) univ)
    (hEq : u = f + boundedTranslateIntegralV1 H u) :
    ContDiffOn ℝ n u (Ioi (0 : ℝ)) := by
  induction n with
  | zero => simpa only [Nat.cast_zero, contDiffOn_zero] using hUc
  | succ n ih =>
    have hle : (n : ℕ∞ω) ≤ (n+1 : ℕ) := by exact_mod_cast Nat.le_succ n
    have hprev := ih (hHreg.of_le hle) (hFreg.of_le hle)
    simpa only [← Nat.cast_succ] using
      (causalConvolutionEquation_localGainV1 H f u n hHm hH hu hHz huz hHmass
        (by simpa only [← Nat.cast_succ] using hHreg)
        (by simpa only [← Nat.cast_succ] using hFreg) hprev hBV hEq)

theorem solution
    (K R : ℝ → ℝ) (n : ℕ)
    (hKm : Measurable K) (hRm : Measurable R)
    (hKI : Integrable K volume) (hRI : Integrable R volume)
    (hKz : ∀ t ≤ 0, K t = 0) (hRz : ∀ t ≤ 0, R t = 0)
    (hKmLt : (∫ t : ℝ, ‖K t‖) < 1) (hRmLt : (∫ t : ℝ, ‖R t‖) < 1)
    (hKc : ContinuousOn K (Ioi (0 : ℝ))) (hRc : ContinuousOn R (Ioi (0 : ℝ)))
    (hKBV : BoundedVariationOn (fun t : ℝ => t * K t) univ)
    (hRBV : BoundedVariationOn (fun t : ℝ => t * R t) univ)
    (hEq : R = K + boundedTranslateIntegralV1 K R) :
    ContDiffOn ℝ n R (Ioi (0 : ℝ)) ↔ ContDiffOn ℝ n K (Ioi (0 : ℝ)) := by
  have hSwap (x : ℝ) : boundedTranslateIntegralV1 K R x = boundedTranslateIntegralV1 R K x := by
    unfold boundedTranslateIntegralV1
    rw [← integral_sub_left_eq_self (fun t => K t * R (x-t)) volume x]
    simp only [sub_sub_cancel, mul_comm]
  have hNeg (x : ℝ) : boundedTranslateIntegralV1 (-R) K x = -boundedTranslateIntegralV1 R K x := by
    simp only [boundedTranslateIntegralV1, Pi.neg_apply, neg_mul, MeasureTheory.integral_neg]
  have hRev : K = R + boundedTranslateIntegralV1 (-R) K := by
    funext x
    rw [Pi.add_apply, hNeg, ← hSwap, congrFun hEq x, Pi.add_apply]
    abel
  have hNegLam : (∫ t : ℝ, ‖(-R) t‖) < 1 := by simpa only [Pi.neg_apply, norm_neg] using hRmLt
  have hNegBV : BoundedVariationOn (fun t : ℝ => t * (-R) t) univ := by
    have hi : Isometry (fun x : ℝ => -x) := fun x y => edist_neg_neg _ _
    simpa only [Function.comp_def, Pi.neg_apply, mul_neg] using
      hi.lipschitz.comp_boundedVariationOn hRBV
  constructor
  · intro hR
    exact causalConvolutionEquation_localContDiffV1 (-R) R K n hRm.neg hRI.neg hKI
      (fun t ht => by simp only [Pi.neg_apply, hRz t ht, neg_zero]) hKz hNegLam
      hR.neg hR hKc hNegBV hRev
  · intro hK
    exact causalConvolutionEquation_localContDiffV1 K K R n hKm hKI hRI hKz
      hRz hKmLt hK hK hRc hKBV hEq

