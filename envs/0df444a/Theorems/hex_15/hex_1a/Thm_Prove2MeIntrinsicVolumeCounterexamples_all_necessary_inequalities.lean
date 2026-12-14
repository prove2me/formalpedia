-- Prove2me | Theorems.hex_15.hex_1a.Thm_Prove2MeIntrinsicVolumeCounterexamples_all_necessary_inequalities
-- name    : Prove2MeIntrinsicVolumeCounterexamples.all_necessary_inequalities
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T05:27:30.608037+00:00
-- url     : https://prove2.me/theorems/151a24c3-c08a-507e-b3e5-e8cc6ee8f26e
-- title:
--   Strict positivity and equality in every proposed test
-- statement:
--   For every c>0 the sequence c^k/k! is positive at every k, equals one at zero, and satisfies the conjectured ultra-log-concavity inequality with equality at every positive k. [Original source](https://arxiv.org/html/2507.11626v1#S3.SS4) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/dospolova-germanskov-zaporozhets/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/dospolova-germanskov-zaporozhets/ROOT_REVIEW.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/DospolovaGermanskovZaporozhets.lean)
-- source:
--   Dospolova, Germanskov and Zaporozhets, On Steiner entire function, Conjecture 3.6, https://arxiv.org/html/2507.11626v1#S3.SS4

import Definitions.hex_d0.hex_58.Def_Prove2MeIntrinsicVolumeCounterexamples

open Prove2MeIntrinsicVolumeCounterexamples

open scoped BigOperators

theorem Prove2MeIntrinsicVolumeCounterexamples.all_necessary_inequalities (c : ℝ) (_hc : 0 < c) :
    factorialSequence c 0=1 ∧ (∀ k, 0 < factorialSequence c k) ∧
    ∀ k : ℕ, 0<k →
      (factorialSequence c k)^2 =
        ((k : ℝ)+1)/(k : ℝ)*factorialSequence c (k-1)*factorialSequence c (k+1) := by sorry
