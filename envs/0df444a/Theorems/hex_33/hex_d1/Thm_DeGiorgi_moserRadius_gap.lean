-- Prove2me | Theorems.hex_33.hex_d1.Thm_DeGiorgi_moserRadius_gap
-- name    : DeGiorgi.moserRadius_gap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T19:39:30.443486+00:00
-- url     : https://prove2.me/theorems/33d17f3c-6537-5cb5-9e39-6e929f287266
-- title:
--   De Giorgi: moser Radius gap
-- statement:
--   The De Giorgi construction uses the moser Radius gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Sequences.lean#L81-L86
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Sequences.lean#L81-L86

import Definitions.hex_4a.hex_ed.Def_DeGiorgi_MoserIteration_Constants
import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]

theorem DeGiorgi.moserRadius_gap (n : ℕ) :
    moserRadius n - moserRadius (n + 1) = (1 / 2 : ℝ) ^ (n + 2) := by sorry
