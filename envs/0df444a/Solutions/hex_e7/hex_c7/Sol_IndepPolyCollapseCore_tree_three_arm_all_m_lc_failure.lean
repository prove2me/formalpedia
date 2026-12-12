-- Prove2me | solution 1 for IndepPolyCollapseCore.tree_three_arm_all_m_lc_failure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:10:06.34103+00:00
-- url     : https://prove2.me/submissions/9df82ddf-2e1f-49ef-b6d1-41bc1e916d13

import Definitions.hex_21.hex_ab.Def_IndepPolyCollapseCore_9NX98X
import Theorems.hex_e6.hex_b0.Thm_IndepPolyCollapseCore_exp_dominates_quad_step

open IndepPolyCollapseCore

theorem solution (m : Nat) (hm : 4 ≤ m) :
    (3 * (2 ^ m + m)) * (3 * (2 ^ m + m)) <
    (2 ^ (3 * m) + 3 * ((2 ^ m + m) * (2 ^ m + m)) +
      3 * (m * 2 ^ (m - 1) + m * (m - 1) / 2)) * 1 := by
  have hgap := exp_dominates_quad_step m hm
  have h9 : (3 * (2 ^ m + m)) * (3 * (2 ^ m + m)) = 9 * ((2 ^ m + m) * (2 ^ m + m)) := by
    rw [Nat.mul_assoc 3 (2 ^ m + m) (3 * (2 ^ m + m)),
        Nat.mul_left_comm (2 ^ m + m) 3 (2 ^ m + m),
        ← Nat.mul_assoc 3 3 ((2 ^ m + m) * (2 ^ m + m))]
  rw [h9]
  omega
