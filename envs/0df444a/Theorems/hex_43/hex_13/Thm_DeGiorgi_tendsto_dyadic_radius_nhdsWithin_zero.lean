-- Prove2me | Theorems.hex_43.hex_13.Thm_DeGiorgi_tendsto_dyadic_radius_nhdsWithin_zero
-- name    : DeGiorgi.tendsto_dyadic_radius_nhdsWithin_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:19:19.414978+00:00
-- url     : https://prove2.me/theorems/43132cda-2538-5a6b-bfae-d6f3e223b533
-- title:
--   De Giorgi: tendsto dyadic radius nhds Within zero
-- statement:
--   The De Giorgi construction uses the tendsto dyadic radius nhds Within zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L140-L151
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L140-L151

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.tendsto_dyadic_radius_nhdsWithin_zero {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun n : ℕ => ρ / (2 : ℝ) ^ n) atTop (𝓝[>] 0) := by sorry
