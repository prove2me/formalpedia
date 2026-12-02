-- Prove2me | Theorems.hex_06.hex_27.Thm_DeGiorgi_moserDecayRatio_eq_inv_moserChi
-- name    : DeGiorgi.moserDecayRatio_eq_inv_moserChi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T19:39:30.506+00:00
-- url     : https://prove2.me/theorems/0627b435-4347-5c5e-a001-36af1b36081b
-- title:
--   De Giorgi: moser Decay Ratio eq inv moser Chi
-- statement:
--   The De Giorgi construction uses the moser Decay Ratio eq inv moser Chi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Sequences.lean#L104-L111
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Sequences.lean#L104-L111

import Definitions.hex_4a.hex_ed.Def_DeGiorgi_MoserIteration_Constants
import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]

theorem DeGiorgi.moserDecayRatio_eq_inv_moserChi (hd : 2 < (d : ℝ)) :
    moserDecayRatio d = (moserChi d)⁻¹ := by sorry
