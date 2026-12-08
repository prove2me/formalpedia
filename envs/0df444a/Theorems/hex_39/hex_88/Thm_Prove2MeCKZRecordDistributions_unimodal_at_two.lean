-- Prove2me | Theorems.hex_39.hex_88.Thm_Prove2MeCKZRecordDistributions_unimodal_at_two
-- name    : Prove2MeCKZRecordDistributions.unimodal_at_two
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:15:32.940555+00:00
-- url     : https://prove2.me/theorems/39880122-1345-53ff-9458-f2b9960b7b36
-- title:
--   Four full distributions with a maximum at two
-- statement:
--   At every length at least three, each of four separable-permutation record distributions increases weakly up to two records and decreases weakly after that. [Original source](https://arxiv.org/html/2404.18517v1) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/chen-kitaev-zhang-records/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/chen-kitaev-zhang-records/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/CKZBridge.lean)
-- source:
--   Chen, Kitaev and Zhang, Distributions of statistics on separable permutations, Conjectures 1 and 3, https://arxiv.org/html/2404.18517v1

import Definitions.hex_6a.hex_23.Def_Prove2MeCKZRecordDistributions

open Prove2MeCKZRecordDistributions

open scoped BigOperators

theorem Prove2MeCKZRecordDistributions.unimodal_at_two (n : ℕ) (_hn : 3 ≤ n) (stat : Record) :
    (∀ j < 2, count n stat .all j ≤ count n stat .all (j+1)) ∧
    (∀ j ≥ 2, count n stat .all (j+1) ≤ count n stat .all j) := by sorry
