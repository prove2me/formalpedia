-- Prove2me | Theorems.hex_08.hex_ba.Thm_SZ_isQuadPisot_golden
-- name    : SZ.isQuadPisot_golden
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T20:54:11.050826+00:00
-- url     : https://prove2.me/theorems/08ba5dde-2723-49ba-8e6a-3a6eac751d23
-- title:
--   SZ: is Quad Pisot golden
-- statement:
--   The SZ construction uses the is Quad Pisot golden property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/rwst/Even-Integral/blob/b26ca4e4c4c36b4054e604456af86c2c924d742e/SZ/Classification.lean#L64-L76
-- source:
--   https://github.com/rwst/Even-Integral/blob/b26ca4e4c4c36b4054e604456af86c2c924d742e/SZ/Classification.lean#L64-L76

import Definitions.hex_19.hex_81.Def_SZ_Silver
import Definitions.hex_9e.hex_07.Def_SZ_Tijdeman
import Definitions.hex_93.hex_ca.Def_SZ_QuadThm6
import Definitions.hex_5a.hex_cf.Def_SZ_GoldenS
import Mathlib.Tactic.LinearCombination
import Definitions.hex_73.hex_9b.Def_SZ_Classification
set_option autoImplicit false
open SZ
open Real

theorem SZ.isQuadPisot_golden : IsQuadPisot golden := by sorry
