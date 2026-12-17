-- Prove2me | Theorems.hex_2f.hex_97.Thm_FairCoreImputations_lemma_6
-- name    : FairCoreImputations.lemma_6
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:38:18.163544+00:00
-- url     : https://prove2.me/theorems/2f971193-ac78-5de3-8c36-3609ee3c9243
-- title:
--   Lemma 6 — each essential edge is a fundamental component of H0
-- statement:
--   Let $e=(i,j)\in E$ be an essential edge. Then the component of $H_0$ containing $e$ consists of $i$ and $j$ only, and it is a fundamental component (the profits of its vertices differ between two core imputations).
--
--   Differences from the source:
--   - reading: each essential edge is a fundamental component → the H0-component of the edge has vertex set {i, j} and is fundamental; reason: 'is a component' states that the edge alone forms its component
--   - generalization: weights w : E → Q+ and rational imputations (footnote 6) → real weights a i j ≥ 0 and real payoffs; reason: every rational instance is a real one; the claim does not use rationality, so it specializes to the source
--   - encoding: graph G = (U, V, E) with positive edge weights → matrix a : U → V → ℝ, a ≥ 0, with E = {(i, j) | a i j > 0}; reason: a bijection between instances (a = w on E, 0 off E); pairs of weight 0 change no matching weight
-- source:
--   Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Lemma 6, p. 25 (PDF 26)

import Mathlib
import Definitions.hex_fb.hex_a6.Def_AssignmentGame_CoreLP_Game
import Definitions.hex_1b.hex_09.Def_FairCoreImputations_Basic

namespace FairCoreImputations

open Finset AssignmentGame.CoreLP

/-- Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Lemma 6,
p. 25 (PDF 26): each essential edge is a fundamental component (of `H₀`).

**Formalization Note.** "Is a component" is stated as: the component of `H₀` containing the edge
has exactly its two endpoints as vertices; "fundamental" is Definition 16 (the profits on it are
not the same in all core imputations). -/
theorem lemma_6 {U V : Type*} [Fintype U] [Fintype V] (a : U → V → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (e : U × V) (he : e ∈ edges a) (hess : IsEssentialEdge a e) :
    h0Component a (Sum.inl e.1) = {Sum.inl e.1, Sum.inr e.2} ∧
      IsFundamentalComponent a (h0Component a (Sum.inl e.1)) := by sorry

end FairCoreImputations
