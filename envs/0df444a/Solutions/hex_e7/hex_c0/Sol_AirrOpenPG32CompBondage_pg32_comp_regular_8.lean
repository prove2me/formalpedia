-- Prove2me | solution 1 for AirrOpenPG32CompBondage.pg32_comp_regular_8
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-14T06:17:28.076176+00:00
-- url     : https://prove2.me/submissions/9f6ba204-e0c2-45af-b804-22fc243f98d9

import Definitions.hex_01.hex_dc.Def_AirrOpenPG32CompBondage

open AirrOpenPG32CompBondage

theorem solution :
    (∀ p : Fin 15, degPoint p = 8) ∧ (∀ h : Fin 15, degHyp h = 8) := by
  decide
