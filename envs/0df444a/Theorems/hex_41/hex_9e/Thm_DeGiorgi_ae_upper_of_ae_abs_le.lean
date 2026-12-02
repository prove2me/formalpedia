-- Prove2me | Theorems.hex_41.hex_9e.Thm_DeGiorgi_ae_upper_of_ae_abs_le
-- name    : DeGiorgi.ae_upper_of_ae_abs_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:58:02.335404+00:00
-- url     : https://prove2.me/theorems/419ece3f-0afe-5622-aa3b-3928103b8c21
-- title:
--   De Giorgi: ae upper of ae abs le
-- statement:
--   The De Giorgi construction uses the ae upper of ae abs le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/OscillationDecay.lean#L365-L369
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/OscillationDecay.lean#L365-L369

import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
omit [NeZero d]

theorem DeGiorgi.ae_upper_of_ae_abs_le {μ : Measure E} {u : E → ℝ} {K : ℝ}
    (hu_bound : ∀ᵐ z ∂ μ, |u z| ≤ K) :
    ∀ᵐ z ∂ μ, u z ≤ K := by sorry
