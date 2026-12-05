-- Prove2me | Theorems.hex_1e.hex_5b.Thm_Kyprianou_Ch08_StageB_causalConvolutionEquation_localGainV1
-- name    : Kyprianou.Ch08.StageB.causalConvolutionEquation_localGainV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:42:05.306486+00:00
-- url     : https://prove2.me/theorems/1e5b9fbe-bd2b-5643-9e92-3e29a63764d6
-- title:
--   Local gain of one derivative for a causal convolution equation
-- statement:
--   Under a strict L1 contraction and a weighted variation bound on the kernel, a local causal convolution solution gains a derivative wherever its kernel and forcing have one more derivative.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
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
import Theorems.hex_e5.hex_2c.Thm_Kyprianou_Ch08_StageB_positiveSupportCutoff_contDiffV1
import Theorems.hex_82.hex_3c.Thm_Kyprianou_Ch08_StageB_contDiff_compactSupport_iteratedDeriv_boundV1
import Theorems.hex_66.hex_e8.Thm_Kyprianou_Ch08_StageB_positiveRegularityCutoffs_existsV1
import Theorems.hex_32.hex_b3.Thm_Kyprianou_Ch08_StageB_causalSmoothCutoff_weightedDeriv_integrableV1
import Theorems.hex_69.hex_9b.Thm_Kyprianou_Ch08_StageB_causalWeightedBV_continuousAt_zeroV1
import Theorems.hex_c5.hex_4d.Thm_Kyprianou_Ch08_StageB_shiftCommutator_gainsDerivativeV1
import Theorems.hex_c9.hex_5b.Thm_Kyprianou_Ch08_StageB_integrable_mul_of_measurableNormBoundV1
import Theorems.hex_99.hex_51.Thm_Kyprianou_Ch08_StageB_causalLocalizedIntegralEquationV1
import Theorems.hex_fc.hex_02.Thm_Kyprianou_Ch08_StageB_cutoffShiftCommutator_compactSupportV1
import Theorems.hex_bb.hex_00.Thm_Kyprianou_Ch08_StageB_contDiff_boundedTranslateIntegral_fixedPointV1

open MeasureTheory Set Filter Function Metric Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology ContDiff Convolution
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.causalConvolutionEquation_localGainV1 (H f u : ℝ → ℝ) (n : ℕ)
    (hHm : Measurable H) (hH : Integrable H volume) (hu : Integrable u volume)
    (hHz : ∀ t ≤ 0, H t = 0) (huz : ∀ t ≤ 0, u t = 0)
    (hHmass : (∫ t : ℝ, ‖H t‖) < 1)
    (hHreg : ContDiffOn ℝ ((n : ℕ∞ω) + 1) H (Ioi (0 : ℝ)))
    (hFreg : ContDiffOn ℝ ((n : ℕ∞ω) + 1) f (Ioi (0 : ℝ)))
    (hUreg : ContDiffOn ℝ n u (Ioi (0 : ℝ)))
    (hBV : BoundedVariationOn (fun t : ℝ => t * H t) univ)
    (hEq : u = f + boundedTranslateIntegralV1 H u) :
    ContDiffOn ℝ ((n : ℕ∞ω) + 1) u (Ioi (0 : ℝ)) := by sorry
