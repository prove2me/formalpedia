-- Prove2me | solution 1 for Airr_8QKBGF.SchurGramHouseholderPEnergy.dotFin_comm
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:55:14.543107+00:00
-- url     : https://prove2.me/submissions/577e6a24-79b6-4882-a5f8-457626462c3f

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy

theorem solution : {d : Nat} → (a b : Fin d → Int) → dotFin a b = dotFin b a := by
  intro d
  induction d with
  | zero => intro a b; rfl
  | succ d ih =>
    intro a b
    rw [dotFin, dotFin, Int.mul_comm, ih]
