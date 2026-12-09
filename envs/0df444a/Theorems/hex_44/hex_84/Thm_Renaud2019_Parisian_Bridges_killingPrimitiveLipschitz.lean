-- Prove2me | Theorems.hex_44.hex_84.Thm_Renaud2019_Parisian_Bridges_killingPrimitiveLipschitz
-- name    : Renaud2019.Parisian.Bridges.killingPrimitiveLipschitz
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:48:46.711867+00:00
-- url     : https://prove2.me/theorems/448402e3-45ca-5fbc-b19a-bceeca0202da
-- title:
--   Killing primitive lipschitz
-- statement:
--   The killing primitive lipschitz step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

open MeasureTheory Set intervalIntegral Filter
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.killingPrimitiveLipschitz (g : ℝ → ℝ) (hg : Continuous g) (M p q : ℝ)
    (hM : 0 ≤ M) (hG : ∀ t, ‖g t‖ ≤ M) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    let K (x : ℝ) := q*(∫ u in (0:ℝ)..x,g u)+p*(∫ u in (0:ℝ)..(min x 0),g u)
    LipschitzWith (((p+q)*M).toNNReal) K ∧
      ∀ x ≠ 0, HasDerivAt K ((q+(if x < 0 then p else 0))*g x) x := by sorry
