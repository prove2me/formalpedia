-- Prove2me | Theorems.hex_3c.hex_0b.Thm_LeastSquares_local_gaussian_complexity_bound
-- name    : LeastSquares.local_gaussian_complexity_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:04:21.64473+00:00
-- url     : https://prove2.me/theorems/3c0b0d02-d7c7-5c79-ba51-485a351b95a1
-- title:
--   Least Squares: local gaussian complexity bound
-- statement:
--   Local Gaussian complexity is bounded by entropy integral times (24√2)/√n.
--
--   This is Lemma 5.2 from the plan: combines Dudley's bound with the |Z| ≤ 2·sup Z bound.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L1144-L1177
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L1144-L1177

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric GaussianMeasure
open LeastSquares
variable {X : Type*}

theorem LeastSquares.local_gaussian_complexity_bound (n : ℕ) (hn : 0 < n) (H : Set (X → ℝ))
    (δ : ℝ) (hδ : 0 < δ) (x : Fin n → X)
    (hH_star : IsStarShaped H)
    -- Hypotheses for Dudley application
    (hH_tb : TotallyBounded (empiricalMetricImage n x '' localizedBall H δ x))
    (hfinite : entropyIntegralENNReal (empiricalMetricImage n x '' localizedBall H δ x) (2*δ) ≠ ⊤)
    (hcont : ∀ w, Continuous (fun (v : ↥(empiricalMetricImage n x '' localizedBall H δ x)) =>
      innerProductProcess n v.1 w))
    -- Integrability hypotheses for the |Z| ≤ 2·sup Z bound
    (hint_pos : Integrable (fun w => ⨆ g ∈ localizedBall H δ x, empiricalProcess n x g w)
      (stdGaussianPi n))
    (hint_neg : Integrable (fun w => ⨆ g ∈ localizedBall H δ x, -empiricalProcess n x g w)
      (stdGaussianPi n)) :
    LocalGaussianComplexity n H δ x ≤
    (24 * Real.sqrt 2) / Real.sqrt n * entropyIntegral (empiricalMetricImage n x '' localizedBall H δ x) (2*δ) := by sorry
