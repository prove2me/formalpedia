-- Prove2me | Theorems.hex_12.hex_ae.Thm_FairCoreImputations_lemma_7
-- name    : FairCoreImputations.lemma_7
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:38:35.257525+00:00
-- url     : https://prove2.me/theorems/12aea75f-2009-5434-8ad0-4c9ffb381e3f
-- title:
--   Lemma 7 — a viable-edge component of H0 with |left(C)| ≠ |right(C)| has a unique imputation
-- statement:
--   Let $C$ be a component of $H_0$ all of whose edges are viable. If $|\mathrm{left}(C)|\neq|\mathrm{right}(C)|$ (Definition 17: the essential vertices of $C$ in $U$, resp. $V$), then not all vertices of $C$ are essential and $C$ is a unique imputation component.
--
--   Differences from the source:
--   - reading: a component consisting of viable edges → every H0-edge with an endpoint in C is viable; reason: the edges of a component of H0 are the T0-edges inside it
--   - generalization: weights w : E → Q+ and rational imputations (footnote 6) → real weights a i j ≥ 0 and real payoffs; reason: every rational instance is a real one; the claim does not use rationality, so it specializes to the source
--   - encoding: graph G = (U, V, E) with positive edge weights → matrix a : U → V → ℝ, a ≥ 0, with E = {(i, j) | a i j > 0}; reason: a bijection between instances (a = w on E, 0 off E); pairs of weight 0 change no matching weight
-- source:
--   Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Lemma 7, p. 25 (PDF 26)

import Mathlib
import Definitions.hex_fb.hex_a6.Def_AssignmentGame_CoreLP_Game
import Definitions.hex_1b.hex_09.Def_FairCoreImputations_Basic

namespace FairCoreImputations

open Finset AssignmentGame.CoreLP

/-- Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Lemma 7,
p. 25 (PDF 26): let `C` be a component of `H₀` consisting of viable edges. If
`|left(C)| ≠ |right(C)|` then not all vertices of `C` are essential and `C` is a unique
imputation component.

**Formalization Note.** `C` is the component of `H₀` containing `x`; "consisting of viable
edges" means every `H₀`-edge with an endpoint in `C` is viable. `left(C)` and `right(C)` are as
printed in Definition 17 (the essential vertices of `C` in `U`, resp. `V`); their sizes are
`Set.ncard` of finite sets. -/
theorem lemma_7 {U V : Type*} [Fintype U] [Fintype V] (a : U → V → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (x : U ⊕ V)
    (hviable : ∀ e ∈ tightCore a, Sum.inl e.1 ∈ h0Component a x → IsViableEdge a e)
    (hne : (leftPart a (h0Component a x)).ncard ≠ (rightPart a (h0Component a x)).ncard) :
    (∃ y ∈ h0Component a x, ¬ IsEssential a y) ∧
      IsUniqueImputationComponent a (h0Component a x) := by sorry

end FairCoreImputations
