-- Prove2me | Theorems.hex_3c.hex_43.Thm_DeGiorgi_moserExponentSeq_pos
-- name    : DeGiorgi.moserExponentSeq_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T19:41:02.715862+00:00
-- url     : https://prove2.me/theorems/3c43c81e-891a-57f0-b0ca-6567910ca0b4
-- title:
--   De Giorgi: moser Exponent Seq pos
-- statement:
--   The De Giorgi construction uses the moser Exponent Seq pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Sequences.lean#L113-L116
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Sequences.lean#L113-L116

import Definitions.hex_4a.hex_ed.Def_DeGiorgi_MoserIteration_Constants
import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]

theorem DeGiorgi.moserExponentSeq_pos (hd : 2 < (d : ℝ)) {p₀ : ℝ} (hp₀ : 0 < p₀) (n : ℕ) :
    0 < moserExponentSeq d p₀ n := by sorry
