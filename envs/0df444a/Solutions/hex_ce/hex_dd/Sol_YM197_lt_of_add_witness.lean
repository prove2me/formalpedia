-- Prove2me | solution 1 for YM197.lt_of_add_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:56:34.912914+00:00
-- url     : https://prove2.me/submissions/84f7c80d-4e2e-4545-9fe1-ed8886de055b

import Theorems.hex_fc.hex_44.Thm_YM197_le_add_right_z

open YM197

theorem solution {a b : Nat} (k : Nat) (h : Nat.succ a + k = b) : a < b :=
  Eq.ndrec (motive := fun x => Nat.succ a <= x) (le_add_right_z (Nat.succ a) k) h
