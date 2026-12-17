-- Prove2me | Theorems.hex_30.hex_a3.Thm_FairCoreImputations_corollary_5
-- name    : FairCoreImputations.corollary_5
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:38:06.789404+00:00
-- url     : https://prove2.me/theorems/30a3dcca-4a00-524c-8e17-e635befb2bef
-- title:
--   Corollary 5 — the assignment game has a unique leximin core imputation
-- statement:
--   There is exactly one leximin core imputation of the assignment game (Definition 11: increasingly sorted essential profits, lexicographically largest over the core).
--
--   Differences from the source:
--   - generalization: weights w : E → Q+ and rational imputations (footnote 6) → real weights a i j ≥ 0 and real payoffs; reason: every rational instance is a real one; the claim does not use rationality, so it specializes to the source
--   - encoding: graph G = (U, V, E) with positive edge weights → matrix a : U → V → ℝ, a ≥ 0, with E = {(i, j) | a i j > 0}; reason: a bijection between instances (a = w on E, 0 off E); pairs of weight 0 change no matching weight
-- source:
--   Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Corollary 5, p. 14 (PDF 15)

import Mathlib
import Definitions.hex_fb.hex_a6.Def_AssignmentGame_CoreLP_Game
import Definitions.hex_1b.hex_09.Def_FairCoreImputations_Basic

namespace FairCoreImputations

open Finset AssignmentGame.CoreLP

/-- Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Corollary 5,
p. 14 (PDF 15): the assignment game has a unique leximin core imputation (Definition 11: the
essential agents' profits sorted increasingly, lexicographically largest over the core). -/
theorem corollary_5 {U V : Type*} [Fintype U] [Fintype V] (a : U → V → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) :
    ∃! p : Payoff U V, IsLeximinCore a p := by sorry

end FairCoreImputations
