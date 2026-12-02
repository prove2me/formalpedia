-- Prove2me | Theorems.hex_11.hex_9e.Thm_DeGiorgi_holder_implies_campanato
-- name    : DeGiorgi.holder_implies_campanato
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:29:07.92299+00:00
-- url     : https://prove2.me/theorems/119e5d6c-bdf3-5ed5-9005-b2b6f58e408b
-- title:
--   De Giorgi: holder implies campanato
-- statement:
--   A Hölder continuous function has controlled Campanato seminorm.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L1216-L1222
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L1216-L1222

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.holder_implies_campanato
    {u : E → ℝ} {x₀ : E} {R α C_hold : ℝ}
    (hα : 0 < α) (hR : 0 < R) (hC_hold : 0 ≤ C_hold)
    (hhold : ∀ x ∈ Metric.ball x₀ R, ∀ y ∈ Metric.ball x₀ R,
      |u x - u y| ≤ C_hold * ‖x - y‖ ^ α) :
    campanatoSeminorm u x₀ R α ≤ C_hold * (2 : ℝ) ^ α := by sorry
