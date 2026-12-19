-- Prove2me | solution 1 for AirrW2AperiodicEnergy.sign_word_len3_lt_17_12
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-18T18:23:19.976902+00:00
-- url     : https://prove2.me/submissions/8ce78caa-1a43-4557-be1d-6db75002bf46

import Definitions.hex_82.hex_79.Def_AirrW2AperiodicEnergy

open AirrW2AperiodicEnergy

theorem solution :
    ∃ w : Fin 3 → Int, IsSignWord w ∧ 12 * fourthMoment w < 17 * (3 : Int) * 3 := by
  refine ⟨fun i => if i.val = 2 then -1 else 1, ?_, ?_⟩
  · intro i
    by_cases h : i.val = 2 <;> simp [h]
  · decide
