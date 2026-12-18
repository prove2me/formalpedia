-- Prove2me | Theorems.hex_2d.hex_54.Thm_Prove2MeOneStableDomination_one_stable_approximation
-- name    : Prove2MeOneStableDomination.one_stable_approximation
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T05:22:55.116833+00:00
-- url     : https://prove2.me/theorems/2d54fd84-8558-5473-8291-ae7e6997f598
-- title:
--   One universal strategy with the exact approximation ratio
-- statement:
--   There exists a deterministic online selection function. At every prefix it dominates and has size at most (2d+1/2+sqrt(3d²+3d+1/4)) times the optimum, where d is the largest number of earlier neighbors of any vertex. The set never loses a vertex and changes at most once when one vertex arrives. [Original source](https://arxiv.org/html/2412.13358v1#S5) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/de-berg-sadhukhan-spieksma-one-stable-domination/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/de-berg-sadhukhan-spieksma-one-stable-domination/REVIEW.md)
-- source:
--   de Berg, Sadhukhan and Spieksma, Stable Approximation Algorithms for Dominating Set and Independent Set, concluding remarks, https://arxiv.org/html/2412.13358v1#S5

import Definitions.hex_b0.hex_f9.Def_Prove2MeOneStableDomination

open Prove2MeOneStableDomination

open scoped BigOperators

theorem Prove2MeOneStableDomination.one_stable_approximation :
    ∃ S : Strategy,
      (∀ n (G : SimpleGraph (Fin n)),
        Dominates G (S n G) ∧ ((S n G).card : ℝ) ≤ ratio (arrivalDegree G)*optimum G) ∧
      (∀ n (G : SimpleGraph (Fin (n+1))),
        lift (S n (previous G)) ⊆ S (n+1) G ∧ recourse S G ≤ 1) := by sorry
