-- Prove2me | Theorems.hex_12.hex_a1.Thm_DeGiorgi_moserRadius_gt_half
-- name    : DeGiorgi.moserRadius_gt_half
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:54:36.412371+00:00
-- url     : https://prove2.me/theorems/12a1d658-eb58-517b-8692-417f428f4b2f
-- title:
--   De Giorgi: moser Radius gt half
-- statement:
--   Auxiliary closeout: a uniform bound on the iterated `L^{p_n}` quantities gives
--   the a.e. half-ball `L∞` estimate.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Linfty.lean#L22-L26
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Linfty.lean#L22-L26

import Definitions.hex_ff.hex_8c.Def_DeGiorgi_MoserIteration_Iteration
import Definitions.hex_55.hex_d3.Def_DeGiorgi_MoserIteration_Linfty
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserRadius_gt_half (n : ℕ) :
    (1 / 2 : ℝ) < moserRadius n := by sorry
