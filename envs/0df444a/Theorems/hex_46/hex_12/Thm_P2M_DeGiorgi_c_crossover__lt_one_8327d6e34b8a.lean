-- Prove2me | Theorems.hex_46.hex_12.Thm_P2M_DeGiorgi_c_crossover__lt_one_8327d6e34b8a
-- name    : P2M_DeGiorgi_c_crossover__lt_one_8327d6e34b8a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:47:09.455162+00:00
-- url     : https://prove2.me/theorems/461202b1-1d4e-59fc-b1cd-b2c5215beb72
-- title:
--   P2 M De Giorgi c crossover  lt one 8327d6e34b8a: P2 M De Giorgi c crossover  lt one 8327d6e34b8a
-- statement:
--   The P2 M De Giorgi c crossover  lt one 8327d6e34b8a construction uses the P2 M De Giorgi c crossover  lt one 8327d6e34b8a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakHarnack.lean#L118-L127
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakHarnack.lean#L118-L127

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

theorem P2M_DeGiorgi_c_crossover__lt_one_8327d6e34b8a : c_crossover' (d := d) < 1 := by sorry

alias «DeGiorgi».«c_crossover'_lt_one» := P2M_DeGiorgi_c_crossover__lt_one_8327d6e34b8a
