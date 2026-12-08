-- Prove2me | Theorems.hex_44.hex_08.Thm_Prove2MeBigDescentSchurPositivity_all_avoidance_lengths
-- name    : Prove2MeBigDescentSchurPositivity.all_avoidance_lengths
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:35:39.050495+00:00
-- url     : https://prove2.me/theorems/4408b663-1e1c-5341-8d1f-dda905652c7c
-- title:
--   Nonnegative Schur expansion stable in the number of variables
-- statement:
--   For every nonnegative n and positive m, the sum of fundamental quasisymmetric functions indexed by big descents of length-n permutations avoiding the increasing pattern of length m is a nonnegative integer combination of Schur functions of partitions of n. [Original source](https://arxiv.org/abs/2408.15111) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erz-big-descent-schur/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erz-big-descent-schur/AUDIT.md)
-- source:
--   Elizalde, Rivera and Zhuang, Counting Pattern-Avoiding Permutations by Big Descents, Conjecture 4.9, https://arxiv.org/abs/2408.15111

import Definitions.hex_7c.hex_00.Def_Prove2MeBigDescentSchurPositivity

open Prove2MeBigDescentSchurPositivity

open scoped BigOperators

theorem Prove2MeBigDescentSchurPositivity.all_avoidance_lengths (n m : ℕ) (hm : 0 < m) :
    ∃ shapes : Finset (List ℕ), (∀ shape ∈ shapes, IsPartition n shape) ∧
      ∃ c : List ℕ → ℕ, ∀ q : ℕ,
        enumerator n m q = ∑ shape ∈ shapes, MvPolynomial.C (c shape) * schur shape q := by sorry
