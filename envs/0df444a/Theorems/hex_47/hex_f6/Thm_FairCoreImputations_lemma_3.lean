-- Prove2me | Theorems.hex_47.hex_f6.Thm_FairCoreImputations_lemma_3
-- name    : FairCoreImputations.lemma_3
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:45:27.834953+00:00
-- url     : https://prove2.me/theorems/47f67643-c56c-5967-a026-55f7707f0fb9
-- title:
--   Lemma 3 — a cooperative game with non-empty core has a unique leximin imputation
-- statement:
--   Let $(N,c)$ be a cooperative game on a finite agent set whose core (nonnegative imputations $p$ with $p(N)=c(N)$ and $p(S)\ge c(S)$ for all $S$) is non-empty. Then there is exactly one leximin imputation: a core imputation whose increasingly sorted profit list is lexicographically largest over the core.
--
--   Differences from the source:
--   - generalization: c : 2^N → Q+ and imputations p : N → Q+ → c : Finset N → ℝ (any sign) and real imputations p ≥ 0; reason: the averaging argument uses only convexity of the core; rational nonnegative games are a special case
-- source:
--   Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Lemma 3, p. 14 (PDF 15)

import Mathlib
import Definitions.hex_fb.hex_a6.Def_AssignmentGame_CoreLP_Game
import Definitions.hex_1b.hex_09.Def_FairCoreImputations_Basic
import Definitions.hex_14.hex_05.Def_FairCoreImputations_CoopGame

namespace FairCoreImputations

open Finset AssignmentGame.CoreLP

/-- Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Lemma 3,
p. 14 (PDF 15): a game `(N, c)` having a non-empty core admits a unique leximin imputation.

**Formalization Note.** `(N, c)` is any finite cooperative game with a real characteristic
function (the paper's `c : 2^N → ℚ₊`, rational and nonnegative, is a special case); imputations
are nonnegative (Definition 3). The leximin imputation sorts the profits of all agents of `N`
increasingly and is lexicographically largest over the core. -/
theorem lemma_3 {N : Type*} [Fintype N] (c : Finset N → ℝ) (hc : (gameCore c).Nonempty) :
    ∃! p : N → ℝ, IsLeximinImputation c p := by sorry

end FairCoreImputations
