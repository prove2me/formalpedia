-- Prove2me | Theorems.hex_00.hex_56.Thm_Prove2MeWeltonCompleteFactorLowerGP_complete_factor_gap
-- name    : Prove2MeWeltonCompleteFactorLowerGP.complete_factor_gap
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T03:37:54.722574+00:00
-- url     : https://prove2.me/theorems/00561af1-a4b0-58eb-a994-39ee180a121b
-- title:
--   A Cartesian product with a six-vertex maximal set and arbitrarily large factor minima
-- statement:
--   For every M≥7, the complete graph on M vertices and a connected graph on 6+6M vertices each have all maximal general-position sets of size at least M. Their product has a maximal set of exactly six vertices. [Original source](https://arxiv.org/html/2404.19451#S2) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/welton-khudairi-tuite-lower-gp-product/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/welton-khudairi-tuite-lower-gp-product/AUDIT.md)
-- source:
--   Welton–Khudairi–Tuite, journal Conjecture 3 and arXiv Conjecture 2.10, later complete-factor construction, https://arxiv.org/html/2404.19451#S2

import Definitions.hex_62.hex_e4.Def_Prove2MeWeltonCompleteFactorLowerGP

open Prove2MeWeltonCompleteFactorLowerGP

open scoped BigOperators

theorem Prove2MeWeltonCompleteFactorLowerGP.complete_factor_gap (M : ℕ) (hM : 7 ≤ M) :
    ∃ H : SimpleGraph (Fin (6+6*M)), H.Connected ∧
      (∀ S : Finset (Fin M), MaximalGP (⊤ : SimpleGraph (Fin M)) S → S.card=M) ∧
      (∀ S : Finset (Fin (6+6*M)), MaximalGP H S → M ≤ S.card) ∧
      ∃ S : Finset (Fin M × Fin (6+6*M)), MaximalGP (Cart ⊤ H) S ∧ S.card=6 := by sorry
