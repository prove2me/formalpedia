-- Prove2me | Theorems.hex_12.hex_25.Thm_Prove2MePermutationDigraphGP_density_bounds
-- name    : Prove2MePermutationDigraphGP.density_bounds
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T07:51:45.678025+00:00
-- url     : https://prove2.me/theorems/122575f5-52c4-5ddd-b935-356019fb0963
-- title:
--   Uniform lower and upper general-position density bounds
-- statement:
--   On the same domain, the ratio of the general-position number to the vertex count (N) falling k lies between 2/(3 e k) and 2/(2k+1), inclusive. [Original source](https://arxiv.org/html/2604.15909#S3.SS3) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/permutation-digraph-general-position/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/permutation-digraph-general-position/AUDIT.md)
-- source:
--   Chandran–Di Stefano–Erskine–Haritha–Thomas–Tuite, conjecture after Theorem 3.6, https://arxiv.org/html/2604.15909#S3.SS3

import Definitions.hex_c9.hex_de.Def_Prove2MePermutationDigraphGP

open Prove2MePermutationDigraphGP

open scoped BigOperators

theorem Prove2MePermutationDigraphGP.density_bounds (k d : ℕ) (hk : 3 ≤ k) (hd : 2*k ≤ d) :
    let density := (gp (Arc k (k+d)) : ℝ)/((k+d).descFactorial k : ℝ)
    (2 : ℝ)/(3*Real.exp 1*k) ≤ density ∧ density ≤ 2/(2*k+1) := by sorry
