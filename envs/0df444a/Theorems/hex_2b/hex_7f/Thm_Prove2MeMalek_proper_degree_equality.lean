-- Prove2me | Theorems.hex_2b.hex_7f.Thm_Prove2MeMalek_proper_degree_equality
-- name    : Prove2MeMalek.proper_degree_equality
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T04:55:45.026551+00:00
-- url     : https://prove2.me/theorems/2b7ff518-0304-5deb-8c14-002d6520e6e2
-- title:
--   Equality for every proper degree at least two
-- statement:
--   For 2 ≤ k < n, equality in the transform inequality holds exactly when A is the constant doubly stochastic matrix with entries 1/n. [Original source](https://users.monash.edu.au/~iwanless/papers/permsurveyLAA.pdf) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/malek-subpermanent/proof.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/malek-subpermanent/review-inequalities.md)
-- source:
--   M. Malek’s endpoint conjecture; Cheon and Wanless, permanents survey, §5, p. 324; Minc Conjecture 3 discussion, https://users.monash.edu.au/~iwanless/papers/permsurveyLAA.pdf

import Definitions.hex_50.hex_68.Def_Prove2MeMalek

open Prove2MeMalek

open scoped BigOperators

theorem Prove2MeMalek.proper_degree_equality {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : DoublyStochastic A)
    (k : ℕ) (hk : 2 ≤ k) (hkn : k < n) :
    subpermanents (negativeTransform A) k = subpermanents A k ↔
      (∀ i j, A i j = 1 / (n : ℝ)) := by sorry
