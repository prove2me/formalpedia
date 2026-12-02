-- Prove2me | Theorems.hex_35.hex_27.Thm_DeGiorgi_C_weakHarnack_of_eq
-- name    : DeGiorgi.C_weakHarnack_of_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:47:50.208628+00:00
-- url     : https://prove2.me/theorems/35277d70-6fef-57a5-903c-06d4b479e73e
-- title:
--   De Giorgi: C weak Harnack of eq
-- statement:
--   The De Giorgi construction uses the C weak Harnack of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/ScaledBallEstimates.lean#L32-L34
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/ScaledBallEstimates.lean#L32-L34

import Definitions.hex_57.hex_90.Def_DeGiorgi_BallScaling
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Definitions.hex_38.hex_9b.Def_DeGiorgi_WeakHarnack
import Definitions.hex_2f.hex_45.Def_DeGiorgi_ScaledBallEstimates
set_option autoImplicit false
noncomputable section
open MeasureTheory
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.C_weakHarnack_of_eq (hd : 2 < (d : ℝ)) :
    C_weakHarnack_of d = C_weakHarnack d hd := by sorry
