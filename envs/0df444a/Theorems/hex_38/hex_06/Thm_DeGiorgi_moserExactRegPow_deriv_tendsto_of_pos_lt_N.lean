-- Prove2me | Theorems.hex_38.hex_06.Thm_DeGiorgi_moserExactRegPow_deriv_tendsto_of_pos_lt_N
-- name    : DeGiorgi.moserExactRegPow_deriv_tendsto_of_pos_lt_N
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:45:17.508158+00:00
-- url     : https://prove2.me/theorems/380667bc-3022-5976-b42f-861a24f5ed9a
-- title:
--   De Giorgi: moser Exact Reg Pow deriv tendsto of pos lt N
-- statement:
--   The De Giorgi construction uses the moser Exact Reg Pow deriv tendsto of pos lt N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L774-L798
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L774-L798

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserExactRegPow_deriv_tendsto_of_pos_lt_N
    {N p t : ℝ}
    (ht0 : 0 < t) (htN : t < N) :
    Tendsto (fun n : ℕ => deriv (moserExactRegPow (moserEpsSeq n) N p) t)
      atTop (nhds ((p / 2) * t ^ (p / 2 - 1))) := by sorry
