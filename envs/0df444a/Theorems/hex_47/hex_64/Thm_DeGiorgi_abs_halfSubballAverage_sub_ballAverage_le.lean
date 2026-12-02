-- Prove2me | Theorems.hex_47.hex_64.Thm_DeGiorgi_abs_halfSubballAverage_sub_ballAverage_le
-- name    : DeGiorgi.abs_halfSubballAverage_sub_ballAverage_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:15:56.746009+00:00
-- url     : https://prove2.me/theorems/47643937-4488-534d-a056-5abfbf195217
-- title:
--   De Giorgi: abs half Subball Average sub ball Average le
-- statement:
--   The De Giorgi construction uses the abs half Subball Average sub ball Average le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L283-L359
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L283-L359

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.abs_halfSubballAverage_sub_ballAverage_le
    {u : E → ℝ} {x c : E} {r : ℝ}
    (hr : 0 < r)
    (hsub : Metric.ball c (r / 2) ⊆ Metric.ball x r)
    (hu_int : IntegrableOn u (Metric.ball x r) volume) :
    |⨍ z in Metric.ball c (r / 2), u z ∂volume - ⨍ z in Metric.ball x r, u z ∂volume|
      ≤ (2 : ℝ) ^ d *
        ⨍ z in Metric.ball x r, |u z - ⨍ w in Metric.ball x r, u w| ∂volume := by sorry
