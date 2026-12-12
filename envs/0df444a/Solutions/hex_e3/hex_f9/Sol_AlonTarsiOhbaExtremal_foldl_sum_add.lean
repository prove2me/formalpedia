-- Prove2me | solution 1 for AlonTarsiOhbaExtremal.foldl_sum_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:50:34.778005+00:00
-- url     : https://prove2.me/submissions/ff89d477-b406-4aed-988e-e0993355586c

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C
import Theorems.hex_1c.hex_48.Thm_AlonTarsiOhbaExtremal_range_succ_foldl

open AlonTarsiOhbaExtremal

theorem solution (n : Nat) (f g : Nat → Int) :
    (List.range n).foldl (fun acc x => acc + (f x + g x)) 0
      = (List.range n).foldl (fun acc x => acc + f x) 0
        + (List.range n).foldl (fun acc x => acc + g x) 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [range_succ_foldl, range_succ_foldl, range_succ_foldl, ih]
    omega
