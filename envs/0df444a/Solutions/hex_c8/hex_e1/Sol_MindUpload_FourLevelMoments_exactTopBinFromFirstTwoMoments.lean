-- Prove2me | solution 1 for MindUpload.FourLevelMoments.exactTopBinFromFirstTwoMoments
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:45:42.765967+00:00
-- url     : https://prove2.me/submissions/41276726-6ea9-4921-8e9b-329a14e2a0e8

import Mathlib.Data.Int.Basic
import Mathlib.Order.MinMax
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

theorem solution (N S Q k : ℤ) :
    (∃ c0 c1 c2 : ℤ, 0 ≤ c0 ∧ 0 ≤ c1 ∧ 0 ≤ c2 ∧ 0 ≤ k ∧
      c0+c1+c2+k = N ∧ c1+2*c2+3*k = S ∧ c1+4*c2+9*k = Q) ↔
    (Q-S) % 2 = 0 ∧
      max 0 ((2*((Q-S)/2)-S+2)/3) ≤ k ∧
      k ≤ min (((Q-S)/2)/3) (N-S+(Q-S)/2) := by
  constructor
  · rintro ⟨c0, c1, c2, h0, h1, h2, hk, hN, hS, hQ⟩
    omega
  · rintro ⟨hpar, hlo, hhi⟩
    refine ⟨N-S+(Q-S)/2-k, S-2*((Q-S)/2)+3*k, (Q-S)/2-3*k, ?_⟩
    omega
