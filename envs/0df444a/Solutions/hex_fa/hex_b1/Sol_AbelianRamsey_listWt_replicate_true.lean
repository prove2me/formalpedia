-- Prove2me | solution 1 for AbelianRamsey.listWt_replicate_true
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:22:27.975954+00:00
-- url     : https://prove2.me/submissions/06fa7f31-77eb-4e62-bb31-83637b43842d

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E
import Theorems.hex_68.hex_cd.Thm_AbelianRamsey_listWt_append

open AbelianRamsey

theorem solution (n : Nat) : listWt (List.replicate n true) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change listWt ([true] ++ List.replicate n true) = n + 1
    rw [listWt_append, ih]
    change 1 + n = n + 1; omega
