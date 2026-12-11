-- Prove2me | solution 1 for YM185.symanzik_o4_unique_weights
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:49:19.846905+00:00
-- url     : https://prove2.me/submissions/8b9bc0d3-392c-4dfe-bac0-c377dc1cc866

import Definitions.hex_a0.hex_ec.Def_Core_9VDV91
import Theorems.hex_b4.hex_75.Thm_YM185_nat_add_mul_c
import Theorems.hex_21.hex_f2.Thm_YM185_nat_add_right_cancel_c
import Theorems.hex_97.hex_11.Thm_YM185_nat_mul_assoc_c

open YM185

theorem solution
    (pt ns q : Nat)
    (h_norm : 4 * pt = 4 * q + 12 * ns)
    (h_o4   : 2 * pt = 12 * ns) :
    pt = 2 * q ∧ 3 * ns = q ∧
    (2 * 4 * 3 = 4 * 3 + 12) ∧ (2 * 2 * 3 = 12) := by
  have h4 : 4 * pt = 2 * pt + 2 * pt := nat_add_mul_c 2 2 pt
  have h1 : 2 * pt + 12 * ns = 4 * q + 12 * ns :=
    Eq.trans (congrArg (2 * pt + ·) h_o4.symm) (Eq.trans h4.symm h_norm)
  have h2pt : 2 * pt = 4 * q := nat_add_right_cancel_c (2 * pt) (4 * q) (12 * ns) h1
  have h4q : 4 * q = 2 * (2 * q) := nat_mul_assoc_c 2 2 q
  have hpt : pt = 2 * q :=
    Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 1) (Eq.trans h2pt h4q)
  have h12 : 12 * ns = 4 * (3 * ns) := nat_mul_assoc_c 4 3 ns
  have h4eq : 4 * q = 4 * (3 * ns) :=
    Eq.trans h4q (Eq.trans (Eq.trans (congrArg (2 * ·) hpt.symm) h_o4) h12)
  have hns : 3 * ns = q :=
    (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 3) h4eq).symm
  exact ⟨hpt, hns, rfl, rfl⟩
