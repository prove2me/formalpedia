-- Prove2me | solution 2 for IndepPolyCollapseCore.pow_two_add_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:09:43.444124+00:00
-- url     : https://prove2.me/submissions/435144ba-16d8-4cd9-9021-347c480fcec2

import Definitions.hex_21.hex_ab.Def_IndepPolyCollapseCore_9NX98X

open IndepPolyCollapseCore

theorem solution (m : Nat) (hm : 4 ≤ m) : m ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
      by_cases hk : 4 ≤ k
      · have ihk := ih hk
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        rw [Nat.pow_succ]
        omega
      · have hkeq : k = 3 := by omega
        subst hkeq
        decide
