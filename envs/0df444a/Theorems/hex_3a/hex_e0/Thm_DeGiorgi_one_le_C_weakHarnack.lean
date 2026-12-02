-- Prove2me | Theorems.hex_3a.hex_e0.Thm_DeGiorgi_one_le_C_weakHarnack
-- name    : DeGiorgi.one_le_C_weakHarnack
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:47:25.239457+00:00
-- url     : https://prove2.me/theorems/3ae0d81d-204e-5281-83b3-032fcd60d1af
-- title:
--   De Giorgi: one le C weak Harnack
-- statement:
--   The De Giorgi construction uses the one le C weak Harnack property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakHarnack.lean#L551-L555
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakHarnack.lean#L551-L555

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

theorem DeGiorgi.one_le_C_weakHarnack (hd : 2 < (d : ℝ)) : 1 ≤ C_weakHarnack (d := d) hd := by sorry
