-- Prove2me | solution 2 for Airr_8QKBGF.SchurGramHouseholderPEnergy.dotFin_comm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:56:30.772711+00:00
-- url     : https://prove2.me/submissions/62ea5c3b-c9aa-466e-b9cb-7195ca983b1c

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem solution : {d : Nat} → (a b : Fin d → Int) → dotFin a b = dotFin b a
  | 0, _, _ => rfl
  | d + 1, a, b => by
    simp only [dotFin]
    rw [solution (fun i => a i.succ) (fun i => b i.succ), Int.mul_comm]
