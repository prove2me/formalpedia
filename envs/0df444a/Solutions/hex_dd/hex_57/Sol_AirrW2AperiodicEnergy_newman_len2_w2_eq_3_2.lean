-- Prove2me | solution 1 for AirrW2AperiodicEnergy.newman_len2_w2_eq_3_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-18T18:24:40.383781+00:00
-- url     : https://prove2.me/submissions/4aa5312f-9bd8-4ac9-9895-af5c9e2964ec

import Definitions.hex_82.hex_79.Def_AirrW2AperiodicEnergy

open AirrW2AperiodicEnergy

theorem solution :
    ∃ u : Fin 2 → Int, IsNewmanWord u ∧ wordWeight u = 2 ∧
      2 * fourthMoment u = 3 * wordWeight u * wordWeight u := by
  refine ⟨fun _ => 1, ?_, ?_, ?_⟩
  · intro i; exact Or.inr rfl
  · decide
  · decide
