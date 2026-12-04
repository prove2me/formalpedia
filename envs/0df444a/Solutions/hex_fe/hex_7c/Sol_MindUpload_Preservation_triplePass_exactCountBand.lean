-- Prove2me | solution 1 for MindUpload.Preservation.triplePass_exactCountBand
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-04T13:24:07.29995+00:00
-- url     : https://prove2.me/submissions/eaed63f8-efe7-4969-91e8-3441070ea5ae

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

theorem solution (N A B C AB AC BC k : ℤ) :
    (∃ u000 u001 u010 u011 u100 u101 u110 : ℤ,
      0 ≤ u000 ∧ 0 ≤ u001 ∧ 0 ≤ u010 ∧ 0 ≤ u011 ∧
      0 ≤ u100 ∧ 0 ≤ u101 ∧ 0 ≤ u110 ∧ 0 ≤ k ∧
      u000 + u001 + u010 + u011 + u100 + u101 + u110 + k = N ∧
      u100 + u101 + u110 + k = A ∧
      u010 + u011 + u110 + k = B ∧
      u001 + u011 + u101 + k = C ∧
      u110 + k = AB ∧ u101 + k = AC ∧ u011 + k = BC) ↔
    (0 ≤ k ∧ AB + AC - A ≤ k ∧ AB + BC - B ≤ k ∧ AC + BC - C ≤ k ∧
     k ≤ AB ∧ k ≤ AC ∧ k ≤ BC ∧ k ≤ N - A - B - C + AB + AC + BC) := by
  constructor
  · rintro ⟨u000, u001, u010, u011, u100, u101, u110,
      h000, h001, h010, h011, h100, h101, h110,
      hk, hN, hA, hB, hC, hAB, hAC, hBC⟩
    refine ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨hk, h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨N - A - B - C + AB + AC + BC - k, C - AC - BC + k, B - AB - BC + k, BC - k,
      A - AB - AC + k, AC - k, AB - k,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
