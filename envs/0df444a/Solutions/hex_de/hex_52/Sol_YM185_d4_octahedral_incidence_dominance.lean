-- Prove2me | solution 1 for YM185.d4_octahedral_incidence_dominance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:49:58.596677+00:00
-- url     : https://prove2.me/submissions/72464b11-330a-4e35-aa34-91dc1a17d3c7

import Definitions.hex_a0.hex_ec.Def_Core_9VDV91
import Theorems.hex_b4.hex_75.Thm_YM185_nat_add_mul_c
import Theorems.hex_97.hex_11.Thm_YM185_nat_mul_assoc_c

open YM185

theorem solution
    (E_tri E_sq ns q : Nat)
    (h_oct : E_sq ≤ 3 * E_tri) :
    (12 * 8 = 3 * 32) ∧
    (12 * 3 = 2 * 18) ∧
    (3 * E_tri + E_sq ≤ 6 * E_tri) ∧
    (q * E_tri + ns * E_sq ≤ (q + 3 * ns) * E_tri) := by
  have hsym : 3 * E_tri + E_sq ≤ 6 * E_tri :=
    (nat_add_mul_c 3 3 E_tri).symm ▸ Nat.add_le_add_left h_oct (3 * E_tri)
  have hmul : ns * E_sq ≤ ns * (3 * E_tri) := Nat.mul_le_mul_left ns h_oct
  have hswap : ns * (3 * E_tri) = 3 * ns * E_tri :=
    Eq.trans (nat_mul_assoc_c ns 3 E_tri).symm (congrArg (· * E_tri) (Nat.mul_comm ns 3))
  have hgen : q * E_tri + ns * E_sq ≤ (q + 3 * ns) * E_tri :=
    (nat_add_mul_c q (3 * ns) E_tri).symm ▸
      Nat.add_le_add_left (hswap ▸ hmul) (q * E_tri)
  exact ⟨rfl, rfl, hsym, hgen⟩
