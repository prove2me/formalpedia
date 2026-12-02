-- Prove2me | Theorems.hex_26.hex_ff.Thm_DeGiorgi_C_harnack_le_C_holder_Moser
-- name    : DeGiorgi.C_harnack_le_C_holder_Moser
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:59:35.149978+00:00
-- url     : https://prove2.me/theorems/26ffc838-68b1-410a-9981-c792135a3231
-- title:
--   De Giorgi: C harnack le C holder Moser
-- statement:
--   The De Giorgi construction uses the C harnack le C holder Moser property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/OscillationDecay.lean#L45-L74
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/OscillationDecay.lean#L45-L74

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

theorem DeGiorgi.C_harnack_le_C_holder_Moser :
    C_harnack d ≤ C_holder_Moser d := by sorry
