-- Prove2me | solution 1 for AbelianRamsey.listWt_replicate_false
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:22:11.454195+00:00
-- url     : https://prove2.me/submissions/9639b0fd-bcdc-4007-8543-e8dfc6abbd8f

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E
import Theorems.hex_68.hex_cd.Thm_AbelianRamsey_listWt_append

open AbelianRamsey

theorem solution (n : Nat) : listWt (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change listWt ([false] ++ List.replicate n false) = 0
    rw [listWt_append, ih]; rfl
