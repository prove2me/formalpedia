-- Prove2me | solution 1 for Airr_9S1RQJ.SchurGramHouseholderPEnergy.dotFin_sub_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:59:17.09289+00:00
-- url     : https://prove2.me/submissions/d30290f6-54da-40f3-ae8b-6aaa7b7df456

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem solution : {d : Nat} → (a b c : Fin d → Int) →
    dotFin (fun i => a i - b i) c = dotFin a c - dotFin b c
  | 0, _, _, _ => rfl
  | d + 1, a, b, c => by
    simp only [dotFin]
    rw [solution (fun i => a i.succ) (fun i => b i.succ) (fun i => c i.succ), Int.sub_mul]
    omega
