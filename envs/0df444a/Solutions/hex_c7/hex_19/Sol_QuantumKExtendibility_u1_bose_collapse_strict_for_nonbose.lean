-- Prove2me | solution 1 for QuantumKExtendibility.u1_bose_collapse_strict_for_nonbose
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:32:41.242964+00:00
-- url     : https://prove2.me/submissions/fd752991-3903-43f6-ba6c-49ffca527006

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0

open QuantumKExtendibility

theorem solution
    (k r q : Nat) (hr : 1 ≤ r) (hrq : r ≤ q) (hbound : q + 1 + r ≤ k) :
    (q + 1 - r) * (k - r - q) < (q + 1) * (k - q) := by
  have h1 : q + 1 - r < q + 1 := by omega
  have h2 : k - r - q ≤ k - q := by omega
  have hpos : 0 < k - q := by omega
  have step1 : (q + 1 - r) * (k - r - q) ≤ (q + 1 - r) * (k - q) := Nat.mul_le_mul_left _ h2
  have step2 : (q + 1 - r) * (k - q) < (q + 1) * (k - q) := Nat.mul_lt_mul_of_pos_right h1 hpos
  omega
