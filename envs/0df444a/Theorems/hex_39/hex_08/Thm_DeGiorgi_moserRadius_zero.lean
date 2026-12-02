-- Prove2me | Theorems.hex_39.hex_08.Thm_DeGiorgi_moserRadius_zero
-- name    : DeGiorgi.moserRadius_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T19:39:35.572159+00:00
-- url     : https://prove2.me/theorems/3908df33-dc00-50e3-9477-8a0615b8b26b
-- title:
--   De Giorgi: moser Radius zero
-- statement:
--   The De Giorgi construction uses the moser Radius zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Sequences.lean#L64-L66
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Sequences.lean#L64-L66

import Definitions.hex_4a.hex_ed.Def_DeGiorgi_MoserIteration_Constants
import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]

theorem DeGiorgi.moserRadius_zero :
    moserRadius 0 = 1 := by sorry
