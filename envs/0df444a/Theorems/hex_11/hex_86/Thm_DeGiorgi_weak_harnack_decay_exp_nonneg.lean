-- Prove2me | Theorems.hex_11.hex_86.Thm_DeGiorgi_weak_harnack_decay_exp_nonneg
-- name    : DeGiorgi.weak_harnack_decay_exp_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:47:08.295308+00:00
-- url     : https://prove2.me/theorems/11862365-9ac4-5a63-9cc7-5eceab62cf5e
-- title:
--   De Giorgi: weak harnack decay exp nonneg
-- statement:
--   The De Giorgi construction uses the weak harnack decay exp nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakHarnack.lean#L129-L135
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakHarnack.lean#L129-L135

import Definitions.hex_c9.hex_ad.Def_DeGiorgi_Supersolutions
import Definitions.hex_03.hex_73.Def_DeGiorgi_Crossover
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_38.hex_9b.Def_DeGiorgi_WeakHarnack
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.weak_harnack_decay_exp_nonneg (hd : 2 < (d : ℝ)) :
    0 ≤ weak_harnack_decay_exp d := by sorry
