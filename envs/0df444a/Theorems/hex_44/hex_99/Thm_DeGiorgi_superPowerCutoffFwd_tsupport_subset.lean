-- Prove2me | Theorems.hex_44.hex_99.Thm_DeGiorgi_superPowerCutoffFwd_tsupport_subset
-- name    : DeGiorgi.superPowerCutoffFwd_tsupport_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:14:43.356597+00:00
-- url     : https://prove2.me/theorems/44990142-165c-5291-bf30-e33a889014bd
-- title:
--   De Giorgi: super Power Cutoff Fwd tsupport subset
-- statement:
--   The De Giorgi construction uses the super Power Cutoff Fwd tsupport subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/ForwardIteration/Basics.lean#L117-L122
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/ForwardIteration/Basics.lean#L117-L122

import Definitions.hex_c6.hex_d9.Def_DeGiorgi_Supersolutions_RegularizationSupport
import Definitions.hex_a6.hex_d1.Def_DeGiorgi_Supersolutions_ForwardIteration_Basics
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
omit [NeZero d]

theorem DeGiorgi.superPowerCutoffFwd_tsupport_subset
    {u η : E → ℝ} {p s : ℝ}
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    tsupport (superPowerCutoffFwd (d := d) η u p) ⊆ Metric.ball (0 : E) s := by sorry
