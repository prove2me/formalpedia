-- Prove2me | Theorems.hex_15.hex_48.Thm_FairCoreImputations_corollary_2
-- name    : FairCoreImputations.corollary_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:37:55.313612+00:00
-- url     : https://prove2.me/theorems/15486fd5-6e06-56ec-a219-e504d05bd4a6
-- title:
--   Corollary 2 — every subpar team has an essential endpoint
-- statement:
--   If $e=(u,v)\in E$ is a subpar team, then at least one of $u$ and $v$ is essential.
--
--   Differences from the source:
--   - generalization: weights w : E → Q+ and rational imputations (footnote 6) → real weights a i j ≥ 0 and real payoffs; reason: every rational instance is a real one; the claim does not use rationality, so it specializes to the source
--   - encoding: graph G = (U, V, E) with positive edge weights → matrix a : U → V → ℝ, a ≥ 0, with E = {(i, j) | a i j > 0}; reason: a bijection between instances (a = w on E, 0 off E); pairs of weight 0 change no matching weight
-- source:
--   Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Corollary 2, p. 10 (PDF 11)

import Mathlib
import Definitions.hex_fb.hex_a6.Def_AssignmentGame_CoreLP_Game
import Definitions.hex_1b.hex_09.Def_FairCoreImputations_Basic

namespace FairCoreImputations

open Finset AssignmentGame.CoreLP

/-- Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Corollary 2,
p. 10 (PDF 11): if `e = (u, v)` is a subpar team then at least one of `u` and `v` is
essential. -/
theorem corollary_2 {U V : Type*} [Fintype U] [Fintype V] (a : U → V → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (e : U × V) (he : e ∈ edges a) (hs : IsSubparEdge a e) :
    IsEssential a (Sum.inl e.1) ∨ IsEssential a (Sum.inr e.2) := by sorry

end FairCoreImputations
