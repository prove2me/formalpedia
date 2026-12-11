-- Prove2me | solution 1 for FeigeMatrix.constant_trace_hs_radius_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:28:12.067721+00:00
-- url     : https://prove2.me/submissions/00edf413-8313-4350-9146-7b259106bb11

import Definitions.hex_d8.hex_b0.Def_FeigeMatrix_9B98XN

open FeigeMatrix

theorem solution (d trX2 : Nat) (hle : trX2 <= d * d) :
    trX2 - d <= d * (d - 1) := by
  have h : d * (d - 1) = d * d - d := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  omega
