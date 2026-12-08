-- Prove2me | Theorems.hex_05.hex_27.Thm_Prove2MeIntrinsicVolumeCounterexamples_factorial_sequences_impossible
-- name    : Prove2MeIntrinsicVolumeCounterexamples.factorial_sequences_impossible
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:25:27.574508+00:00
-- url     : https://prove2.me/theorems/0527acdc-a744-551b-8484-2454fed45533
-- title:
--   No Gaussian-bounded compact convex body realizes the factorial sequence
-- statement:
--   For every c>0 and every nonempty compact convex subset K of a separable real Hilbert space with finite first intrinsic volume, some intrinsic volume Vₖ(K) differs from c^k/k!. The finite-dimensional intrinsic volumes are the Steiner coefficients and the Hilbert-space volumes take the supremum over all finite-dimensional compact convex subsets. [Original source](https://arxiv.org/html/2507.11626v1#S3.SS4) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/dospolova-germanskov-zaporozhets/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/dospolova-germanskov-zaporozhets/ROOT_REVIEW.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/DospolovaGermanskovZaporozhets.lean)
-- source:
--   Dospolova, Germanskov and Zaporozhets, On Steiner entire function, Conjecture 3.6, https://arxiv.org/html/2507.11626v1#S3.SS4

import Definitions.hex_d0.hex_58.Def_Prove2MeIntrinsicVolumeCounterexamples

open Prove2MeIntrinsicVolumeCounterexamples

open scoped BigOperators

theorem Prove2MeIntrinsicVolumeCounterexamples.factorial_sequences_impossible {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (K : Set H)
    (_hne : K.Nonempty) (_hcpt : IsCompact K) (_hconvex : Convex ℝ K)
    (_hfinite : intrinsicVolume K 1 ≠ ⊤)
    (c : ℝ) (_hc : 0 < c) :
    ¬ ∀ k : ℕ, intrinsicVolume K k = ENNReal.ofReal (factorialSequence c k) := by sorry
