-- Prove2me | Theorems.hex_07.hex_15.Thm_Prove2MePermutationDigraphGP_strict_improvement
-- name    : Prove2MePermutationDigraphGP.strict_improvement
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T07:51:23.832088+00:00
-- url     : https://prove2.me/theorems/07158839-85a6-556c-9d89-ab9f4d72cdf6
-- title:
--   The marker lower bound strictly beats the conjectured value
-- statement:
--   For k≥3, d≥2k, and N=k+d, the directed general-position number of the permutation digraph is at least 3(N−3) falling k−1 and is strictly larger than 2(N−2) falling k−1. [Original source](https://arxiv.org/html/2604.15909#S3.SS3) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/permutation-digraph-general-position/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/permutation-digraph-general-position/AUDIT.md)
-- source:
--   Chandran–Di Stefano–Erskine–Haritha–Thomas–Tuite, conjecture after Theorem 3.6, https://arxiv.org/html/2604.15909#S3.SS3

import Definitions.hex_c9.hex_de.Def_Prove2MePermutationDigraphGP

open Prove2MePermutationDigraphGP

open scoped BigOperators

theorem Prove2MePermutationDigraphGP.strict_improvement (k d : ℕ) (hk : 3 ≤ k) (hd : 2*k ≤ d) :
    3*(k+d-3).descFactorial (k-1) ≤ gp (Arc k (k+d)) ∧
    2*(k+d-2).descFactorial (k-1) < gp (Arc k (k+d)) := by sorry
