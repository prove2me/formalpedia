-- Prove2me | solution 2 for Ning2026AFK.afk_fails_6
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-12T01:01:59.98968+00:00
-- url     : https://prove2.me/submissions/ad5364b6-3c85-4b7e-ab62-a27de61f044a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_7b.hex_97.Def_Ning2026AFK_Defs
import Mathlib
import Theorems.hex_03.hex_81.Thm_Ning2026AFK_thm_3

set_option autoImplicit false

open Ning2026AFK

theorem solution :
    ¬ AFKMulti 6 ∧ ¬ AFKBip 6 ∧ ∃ G : LMG 265 1326, ¬ G.HasDivSubgraph 6 := by
  obtain ⟨hmulti, -, hbip⟩ := Ning2026AFK.thm_3 6 (by norm_num)
  refine ⟨?_, ?_, ⟨hmulti.choose, hmulti.choose_spec⟩⟩
  · intro hAFK
    have h := hAFK 265 1326 (by norm_num) (by norm_num) hmulti.choose
    exact hmulti.choose_spec h
  · intro hAFK
    obtain ⟨Gb, hcol, hedge, hno⟩ := hbip
    have h := hAFK (547 * 6 + 1) (by norm_num) Gb hcol (by rw [hedge]; norm_num)
    exact hno h
