-- Prove2me | Theorems.hex_36.hex_b4.Thm_DeGiorgi_moserRegTestCutoff_nonneg
-- name    : DeGiorgi.moserRegTestCutoff_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:45:55.51425+00:00
-- url     : https://prove2.me/theorems/36b4b45b-5ff0-51bb-b497-bac706c9e0dd
-- title:
--   De Giorgi: moser Reg Test Cutoff nonneg
-- statement:
--   The De Giorgi construction uses the moser Reg Test Cutoff nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/RegularizedWitnesses.lean#L117-L129
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/RegularizedWitnesses.lean#L117-L129

import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
import Definitions.hex_ac.hex_45.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedWitnesses
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.moserRegTestCutoff_nonneg
    {u η : E → ℝ} {ε N p : ℝ}
    (hε : 0 < ε) (hN : 0 ≤ N) (hp : 1 < p) :
    ∀ x, 0 ≤ moserRegTestCutoff η u ε N p x := by sorry
