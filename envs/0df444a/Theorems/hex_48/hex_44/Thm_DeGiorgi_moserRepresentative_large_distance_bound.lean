-- Prove2me | Theorems.hex_48.hex_44.Thm_DeGiorgi_moserRepresentative_large_distance_bound
-- name    : DeGiorgi.moserRepresentative_large_distance_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T01:02:41.641002+00:00
-- url     : https://prove2.me/theorems/4844c140-7948-5183-944a-9c003a6b16c4
-- title:
--   De Giorgi: moser Representative large distance bound
-- statement:
--   The De Giorgi construction uses the moser Representative large distance bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/Representative.lean#L461-L528
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/Representative.lean#L461-L528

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

theorem DeGiorgi.moserRepresentative_large_distance_bound
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 1 < p₀)
    (hsol : IsSolution A.1 u)
    (hInt : IntegrableOn (fun z => |u z| ^ p₀) (Metric.ball (0 : E) 1) volume)
    {x y : E}
    (hx : x ∈ Metric.ball (0 : E) (1 / 2 : ℝ))
    (hy : y ∈ Metric.ball (0 : E) (1 / 2 : ℝ))
    (_hxy_ne : x ≠ y)
    (hlarge : (1 / 8 : ℝ) ≤ ‖x - y‖) :
    |moserRepresentative u x - moserRepresentative u y| ≤
      C_holder_Moser d * moserHolderNorm A u p₀ * ‖x - y‖ ^ moserDecayAlpha A := by sorry
