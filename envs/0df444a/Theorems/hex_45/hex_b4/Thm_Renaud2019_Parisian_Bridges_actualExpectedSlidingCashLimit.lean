-- Prove2me | Theorems.hex_45.hex_b4.Thm_Renaud2019_Parisian_Bridges_actualExpectedSlidingCashLimit
-- name    : Renaud2019.Parisian.Bridges.actualExpectedSlidingCashLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T04:07:06.361717+00:00
-- url     : https://prove2.me/theorems/45b444eb-73be-53b5-8b20-b6e1a5ffeeb1
-- title:
--   Expected convergence for actual controlled cash
-- statement:
--   Combine the pathwise convergence and integrable envelope, using signed Fubini on the actual cash under the adapted band.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_cb.hex_45.Thm_Renaud2019_Parisian_Bridges_actualSlidingCashPathLimit
import Theorems.hex_cf.hex_6c.Thm_Renaud2019_Parisian_Bridges_slidingCashPathEnvelope
import Theorems.hex_e7.hex_1a.Thm_Renaud2019_Parisian_Bridges_expectedSlidingLimitFromPathDCT
import Theorems.hex_9d.hex_9c.Thm_Renaud2019_Parisian_Bridges_nestedBandLeftMeasurable
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.actualExpectedSlidingCashLimit {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (hDm : Measurable (Function.uncurry D)) (x T : ℝ) (hT : 0 < T)
    (hDi : Integrable (D (T+1).toNNReal) P)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hmax : ∀ n, h n ≤ 1) (hlim : Tendsto h atTop (𝓝 0))
    (d f : ℝ → ℝ) (hd : Continuous d) (hf : ∀ z, HasDerivAt f (d z) z)
    (hfB : ∀ z, 0 ≤ f z ∧ f z ≤ 1) (C : ℝ) (hC : 0 ≤ C)
    (hdb : ∀ y, ‖d y‖ ≤ C) (hLip : ∀ u v, |f u-f v| ≤ C*|u-v|)
    (B : ℝ → Ω → ℝ) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ ω, Continuous (fun t => B t ω)) (hBb : ∀ t ω, ‖B t ω‖ ≤ 1)
    (S : ℝ → Set Ω) (hS : Antitone S) (hmS : MeasurableSet {z : ℝ × Ω | z.2 ∈ S z.1}) :
    let X (s : ℝ) (ω : Ω) := L.X s.toNNReal ω
    let l (s : ℝ) (ω : Ω) := D s.toNNReal ω
    let r (s : ℝ) (ω : Ω) := rightLimit D s.toNNReal ω
    let F (n : ℕ) (s : ℝ) (ω : Ω) :=
        B s ω*(f (x+X (s+h n) ω-l s ω)-f (x+X (s+h n) ω-l (s+h n) ω))
    let J (ω : Ω) := ∫ t, (if t ∈ Ioc (0:ℝ) T ∧ (∀ s<t, ω ∈ S s) then
         B t ω*(∫ u in Ioo (0:ℝ) 1, d (x+X t ω-((1-u)*l t ω+u*r t ω))) else 0)
          ∂(dividendMeasure D ω).restrict (Icc 0 (T+1))
    Integrable J P ∧ Tendsto (fun n => (∫ s in Ioo (0:ℝ) T, ∫ ω in S s,F n s ω ∂P)/(h n))
      atTop (𝓝 (∫ ω,J ω ∂P)) := by sorry
