-- Prove2me | Theorems.hex_1f.hex_86.Thm_DeGiorgi_essSup_const_sub_add_ballMeasure
-- name    : DeGiorgi.essSup_const_sub_add_ballMeasure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:58:38.348316+00:00
-- url     : https://prove2.me/theorems/1f86da16-b08e-5014-96f2-57c3a4d1a788
-- title:
--   De Giorgi: ess Sup const sub add ball Measure
-- statement:
--   The De Giorgi construction uses the ess Sup const sub add ball Measure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/OscillationDecay.lean#L419-L447
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/OscillationDecay.lean#L419-L447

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

theorem DeGiorgi.essSup_const_sub_add_ballMeasure
    {u : E → ℝ} {c : E} {r M δ : ℝ}
    (hμ : ballMeasure c r ≠ 0)
    (hu_bdd_below : Filter.IsBoundedUnder (· ≥ ·) (ae (ballMeasure c r)) u)
    (hu_bdd_above : Filter.IsBoundedUnder (· ≤ ·) (ae (ballMeasure c r)) u)
    (hneg_bdd_below :
      Filter.IsBoundedUnder (· ≥ ·) (ae (ballMeasure c r)) (fun z => -u z))
    (hneg_bdd_above :
      Filter.IsBoundedUnder (· ≤ ·) (ae (ballMeasure c r)) (fun z => -u z)) :
    essSup (fun z => M - u z + δ) (ballMeasure c r) =
      M - essInf u (ballMeasure c r) + δ := by sorry
