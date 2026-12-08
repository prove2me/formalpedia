-- Prove2me | Theorems.hex_0a.hex_8d.Thm_Prove2MeErdosBlockingTranslationPlanes_spread_plane_bound
-- name    : Prove2MeErdosBlockingTranslationPlanes.spread_plane_bound
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:29:45.692661+00:00
-- url     : https://prove2.me/theorems/0a8d5845-9409-5351-b271-5cbfae1718eb
-- title:
--   A uniform secant bound for every spread
-- statement:
--   For a finite field of order p^d and a spread of e-dimensional subspaces of a 2e-dimensional vector space, there is a set of projective points meeting every completed line at least once and at most the stated bound. For d≥e+1 it is 1+p^e(p^(e+1)−1)/(p−1), and otherwise p^(e²)+1. [Original source](https://www.erdosproblems.com/1159) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-bounded-blocking-set/PROOF.md)
-- source:
--   Erdős Problem 1159, translation planes of bounded kernel dimension and characteristic, https://www.erdosproblems.com/1159

import Definitions.hex_02.hex_8f.Def_Prove2MeErdosBlockingTranslationPlanes

open Prove2MeErdosBlockingTranslationPlanes

open scoped BigOperators

theorem Prove2MeErdosBlockingTranslationPlanes.spread_plane_bound {K : Type*} [Field K] [Fintype K] (p d e : ℕ) (hp : p.Prime)
    (hcard : Fintype.card K=p^d) (hd : 1 ≤ d) (he : 1 ≤ e)
    (S : Finset (Submodule K (Vector K e))) (hS : Spread S) :
    ∃ B : Set (Point S), (∀ D : Direction S, ∀ a : Vector K e,
      1 ≤ Set.ncard (B ∩ projectiveLine D a) ∧
      Set.ncard (B ∩ projectiveLine D a) ≤ bound p d e) ∧
      1 ≤ Set.ncard (B ∩ infinity S) ∧ Set.ncard (B ∩ infinity S) ≤ bound p d e := by sorry
