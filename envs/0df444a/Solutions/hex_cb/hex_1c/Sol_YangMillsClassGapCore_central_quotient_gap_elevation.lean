-- Prove2me | solution 1 for YangMillsClassGapCore.central_quotient_gap_elevation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:35:31.410584+00:00
-- url     : https://prove2.me/submissions/2079ef5e-bd63-40fe-9055-53c8175263f8

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem solution
    (c : Nat → Nat) (g : Nat) (P : Nat → Prop)
    (hmin : ∀ n, 1 ≤ n → g ≤ c n)
    (hP_nontriv : ∀ n, P n → 1 ≤ n) :
    (∀ n, P n → g ≤ c n)
    ∧ ((∀ n, P n → g < c n) ↔ (∀ n, P n → c n ≠ g)) := by
  constructor
  · intro n hn
    exact hmin n (hP_nontriv n hn)
  · constructor
    · intro hlt n hn
      have h := hlt n hn
      omega
    · intro hne n hn
      have hle := hmin n (hP_nontriv n hn)
      have hdiff := hne n hn
      omega
