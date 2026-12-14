-- Prove2me | Theorems.hex_03.hex_17.Thm_Prove2MeVishnyakovaWeightedRootDisk_sharp_radius
-- name    : Prove2MeVishnyakovaWeightedRootDisk.sharp_radius
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T03:42:39.20678+00:00
-- url     : https://prove2.me/theorems/0317c297-b8f6-5552-8dbd-a9676e03cd68
-- title:
--   Attainment of the maximum unshifted root modulus
-- statement:
--   For each n≥1 and β>0 there are parameters aᵢ in [0,1] and a zero of the inverse interpolation polynomial of modulus n−1+β. [Original source](https://arxiv.org/abs/2608.03723v1) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/vishnyakova-root-radius/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/vishnyakova-root-radius/ROOT_REVIEW.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/VishnyakovaRootRadius.lean)
-- source:
--   Vishnyakova, Polynomially Deformed Normalized Pochhammer Sequences Having Generating Functions With Only Real Non-positive Zeros, weighted open problem, and arXiv:2607.06207v1 Open Problem 6.2, https://arxiv.org/abs/2608.03723v1

import Definitions.hex_30.hex_d1.Def_Prove2MeVishnyakovaWeightedRootDisk

open Prove2MeVishnyakovaWeightedRootDisk

open scoped BigOperators

theorem Prove2MeVishnyakovaWeightedRootDisk.sharp_radius (n : ℕ) (hn : 1 ≤ n) (b : ℝ) (hb : 0 < b) :
    ∃ (a : Fin n → ℝ) (z : ℂ), (∀ i, a i ∈ Set.Icc (0 : ℝ) 1) ∧
      (interpolation b a).eval z = 0 ∧ ‖z‖ = (n : ℝ) - 1 + b := by sorry
