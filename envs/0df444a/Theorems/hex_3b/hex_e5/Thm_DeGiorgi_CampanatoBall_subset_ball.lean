-- Prove2me | Theorems.hex_3b.hex_e5.Thm_DeGiorgi_CampanatoBall_subset_ball
-- name    : DeGiorgi.CampanatoBall.subset_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:27:27.429055+00:00
-- url     : https://prove2.me/theorems/3be56ba8-02f8-5b55-abe9-693698ea5a34
-- title:
--   Campanato Ball: subset ball
-- statement:
--   The Campanato Ball construction uses the subset ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L37-L38
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L37-L38

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.CampanatoBall

theorem DeGiorgi.CampanatoBall.subset_ball {x₀ : E} {R : ℝ} (b : CampanatoBall x₀ R) :
    Metric.ball b.center b.radius ⊆ Metric.ball x₀ R := by sorry
