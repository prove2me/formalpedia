-- Prove2me | Theorems.hex_21.hex_c4.Thm_Prove2MeSteinerbergerFlatTorusLength_exact_attainment
-- name    : Prove2MeSteinerbergerFlatTorusLength.exact_attainment
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T03:54:54.237841+00:00
-- url     : https://prove2.me/theorems/21c4e45c-2cf9-5c90-9216-1448197914f2
-- title:
--   Attainment for every continuous periodic function
-- statement:
--   In any positive dimension, every real continuous function periodic under all integer coordinate translations has a primitive integer direction and base point attaining the maximum absolute closed-geodesic average over all nonzero closed directions. [Attainment proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/steinerberger-closed-geodesic-compactness/ATTAINMENT.md) [Original source](https://doi.org/10.1017/S0004972718001636) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/steinerberger-closed-geodesic-compactness/LENGTH.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/steinerberger-closed-geodesic-compactness/REVIEW.md)
-- source:
--   Stefan Steinerberger, Question 1.3, positive higher-dimensional torus result and length obstruction, https://doi.org/10.1017/S0004972718001636

import Definitions.hex_21.hex_cb.Def_Prove2MeSteinerbergerFlatTorusLength

open Prove2MeSteinerbergerFlatTorusLength

open scoped BigOperators

theorem Prove2MeSteinerbergerFlatTorusLength.exact_attainment (d : ℕ) (hd : 1 ≤ d) (f : Coordinates d → ℝ) (hf : Continuous f) (hP : Periodic f) :
    ∃ x : Coordinates d, ∃ v : Direction d, Primitive v ∧ Maximizes f x v := by sorry
