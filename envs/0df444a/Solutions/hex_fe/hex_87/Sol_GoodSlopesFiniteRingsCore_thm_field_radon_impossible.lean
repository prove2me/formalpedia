-- Prove2me | solution 1 for GoodSlopesFiniteRingsCore.thm_field_radon_impossible
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:11:08.511721+00:00
-- url     : https://prove2.me/submissions/213d2dde-711e-49ef-9f16-d2e88a8873a3

import Definitions.hex_ae.hex_52.Def_GoodSlopesFiniteRingsCore_8MWA0S

open GoodSlopesFiniteRingsCore

theorem solution (q n : Nat) (hq : 2 ≤ q) (h : q * n = 1) : False := by
  match n with
  | 0 =>
    simp at h
  | k + 1 =>
    have hge : 2 ≤ q * (k + 1) := by
      have h1 : q * 1 ≤ q * (k + 1) := Nat.mul_le_mul_left q (Nat.succ_le_succ (Nat.zero_le k))
      rw [Nat.mul_one] at h1
      exact Nat.le_trans hq h1
    rw [h] at hge
    exact Nat.not_succ_le_self 1 hge
