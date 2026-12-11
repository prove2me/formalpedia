-- Prove2me | solution 1 for YMKStringTensions.five_subset_charge_floor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:05:05.705669+00:00
-- url     : https://prove2.me/submissions/1cb87b8e-ef93-40d1-a17f-d8c7bf15b858

import Definitions.hex_de.hex_28.Def_KStringTensionCerts_8TBS0C

open YMKStringTensions

theorem solution (q0 s1 s2 s3 s4 p0 : Nat)
    (h1 : q0 <= s1) (h2 : q0 <= s2) (h3 : q0 <= s3) (h4 : q0 <= s4) (h5 : q0 <= p0) :
    5 * q0 <= s1 + s2 + s3 + s4 + p0 := by
  have h5q : 5 * q0 = q0 + q0 + q0 + q0 + q0 := by
    rw [Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, Nat.one_mul]
  rw [h5q]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4) h5
