-- Prove2me | solution 1 for AlonTarsiOhbaExtremal.sum_div2_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:47:29.049886+00:00
-- url     : https://prove2.me/submissions/85a08aab-1afb-4736-ab7d-732e02c6c34a

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem solution (xs : List Nat) : (xs.map (· / 2)).sum ≤ xs.sum / 2 := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    omega
