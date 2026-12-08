-- Prove2me | solution 1 for F128ChebyshevPrismCoronaCore.chebS_at_two_pair
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:22:22.654849+00:00
-- url     : https://prove2.me/submissions/3ab9d2bc-da90-4ae9-8df9-709eeadc2504

import Definitions.hex_b9.hex_f2.Def_ChebyshevPrismCoronaSNFCore_911900

open F128ChebyshevPrismCoronaCore

theorem solution (k : Nat) :
    chebS 2 k = (k : Int) + 1 ∧ chebS 2 (k + 1) = (k : Int) + 2 := by
  induction k with
  | zero =>
    constructor <;> decide
  | succ m ih =>
    rcases ih with ⟨h0, h1⟩
    refine ⟨h1, ?_⟩
    simp only [chebS] at *
    rw [h1, h0]
    omega
