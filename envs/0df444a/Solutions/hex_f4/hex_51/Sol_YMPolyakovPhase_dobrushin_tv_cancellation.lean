-- Prove2me | solution 1 for YMPolyakovPhase.dobrushin_tv_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:03:27.604518+00:00
-- url     : https://prove2.me/submissions/e68b9a9b-fe30-4bab-8270-5c1c7e5024e1

import Definitions.hex_0e.hex_4e.Def_PolyakovPhaseCerts_8RE990

open YMPolyakovPhase

theorem solution (S e : Nat) (h : e < S) :
    ((S + e) - (S - e)) * S = e * ((S + e) + (S - e)) := by
  have h1 : (S + e) - (S - e) = 2 * e := by omega
  have h2 : (S + e) + (S - e) = 2 * S := by omega
  rw [h1, h2]
  have hL : 2 * e * S = 2 * (e * S) := Nat.mul_assoc 2 e S
  have hR : e * (2 * S) = 2 * (e * S) := by
    rw [← Nat.mul_assoc, Nat.mul_comm e 2, Nat.mul_assoc]
  rw [hL, hR]
