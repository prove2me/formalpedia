-- Prove2me | Theorems.hex_3e.hex_70.Thm_DeGiorgi_smallBall_subset_unitBall
-- name    : DeGiorgi.smallBall_subset_unitBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:59:05.483277+00:00
-- url     : https://prove2.me/theorems/3e70006f-7b02-5c1c-930b-fcb09f9436bc
-- title:
--   De Giorgi: small Ball subset unit Ball
-- statement:
--   The De Giorgi construction uses the small Ball subset unit Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/OscillationDecay.lean#L141-L146
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/OscillationDecay.lean#L141-L146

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

theorem DeGiorgi.smallBall_subset_unitBall
    {c : E} (hc : c ∈ Metric.ball (0 : E) (1 / 2 : ℝ))
    {r : ℝ} (hr : r ≤ (1 / 4 : ℝ)) :
    Metric.ball c r ⊆ Metric.ball (0 : E) 1 := by sorry
