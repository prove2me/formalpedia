-- Prove2me | Theorems.hex_0f.hex_45.Thm_DeGiorgi_moserExponentSeq_ge_initial
-- name    : DeGiorgi.moserExponentSeq_ge_initial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T19:39:31.228489+00:00
-- url     : https://prove2.me/theorems/0f45bd98-45f7-550b-b6a4-ced26ec11739
-- title:
--   De Giorgi: moser Exponent Seq ge initial
-- statement:
--   The De Giorgi construction uses the moser Exponent Seq ge initial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Sequences.lean#L118-L124
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Sequences.lean#L118-L124

import Definitions.hex_4a.hex_ed.Def_DeGiorgi_MoserIteration_Constants
import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]

theorem DeGiorgi.moserExponentSeq_ge_initial (hd : 2 < (d : ℝ)) {p₀ : ℝ} (hp₀ : 0 ≤ p₀)
    (n : ℕ) :
    p₀ ≤ moserExponentSeq d p₀ n := by sorry
