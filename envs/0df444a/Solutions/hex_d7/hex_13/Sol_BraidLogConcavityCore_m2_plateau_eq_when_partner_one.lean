-- Prove2me | solution 1 for BraidLogConcavityCore.m2_plateau_eq_when_partner_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:09:19.006501+00:00
-- url     : https://prove2.me/submissions/2a680fd6-bea9-4330-8f01-1bde8d99c549

import Definitions.hex_b4.hex_47.Def_BraidLogConcavityCore_9PVBDN

open BraidLogConcavityCore

theorem solution (p1 p2 q2 : Nat)
    (hp1 : 1 ≤ p1) (hp2 : 1 ≤ p2) (hdom : p1 + p2 < 1 + q2) :
    m2Plateau p1 p2 1 q2 = natAbsDiff (p1 + p2) (1 + q2) := by
  unfold m2Plateau natAbsDiff
  dsimp only
  split <;> split <;> omega
