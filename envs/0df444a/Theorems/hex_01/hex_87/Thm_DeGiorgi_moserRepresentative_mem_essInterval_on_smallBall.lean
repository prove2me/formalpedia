-- Prove2me | Theorems.hex_01.hex_87.Thm_DeGiorgi_moserRepresentative_mem_essInterval_on_smallBall
-- name    : DeGiorgi.moserRepresentative_mem_essInterval_on_smallBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T01:02:13.977075+00:00
-- url     : https://prove2.me/theorems/018781e4-05c5-53ec-8e4a-c5ef7a82cf63
-- title:
--   De Giorgi: moser Representative mem ess Interval on small Ball
-- statement:
--   The De Giorgi construction uses the moser Representative mem ess Interval on small Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/Representative.lean#L232-L316
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/Representative.lean#L232-L316

import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
import Definitions.hex_96.hex_22.Def_DeGiorgi_Holder_Representative
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))

theorem DeGiorgi.moserRepresentative_mem_essInterval_on_smallBall
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 1 < p₀)
    (hsol : IsSolution A.1 u)
    (hInt : IntegrableOn (fun z => |u z| ^ p₀) (Metric.ball (0 : E) 1) volume)
    {c y : E} (hc : c ∈ Metric.ball (0 : E) (1 / 2 : ℝ))
    {r : ℝ} (hr : 0 < r) (hrq : r ≤ (1 / 4 : ℝ))
    (hy_half : y ∈ Metric.ball (0 : E) (1 / 2 : ℝ))
    (hy_ball : y ∈ Metric.ball c r) :
    essInf u (ballMeasure c r) ≤ dyadicBallAverageLimit u y (1 / 4 : ℝ) ∧
      dyadicBallAverageLimit u y (1 / 4 : ℝ) ≤ essSup u (ballMeasure c r) := by sorry
