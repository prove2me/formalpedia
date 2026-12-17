-- Prove2me | Theorems.hex_01.hex_ec.Thm_FairCoreImputations_lemma_8
-- name    : FairCoreImputations.lemma_8
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:38:41.838203+00:00
-- url     : https://prove2.me/theorems/01eca942-b530-5eec-afc5-f0b1fa253120
-- title:
--   Lemma 8 — a viable-edge component of H0 with |left(C)| = |right(C)| is fundamental iff all its vertices are essential
-- statement:
--   Let $C$ be a component of $H_0$ all of whose edges are viable, with $|\mathrm{left}(C)|=|\mathrm{right}(C)|$. Then $C$ is fundamental if and only if all its vertices are essential.
--
--   Differences from the source:
--   - reading: a component consisting of viable edges → every H0-edge with an endpoint in C is viable; reason: the edges of a component of H0 are the T0-edges inside it
--   - generalization: weights w : E → Q+ and rational imputations (footnote 6) → real weights a i j ≥ 0 and real payoffs; reason: every rational instance is a real one; the claim does not use rationality, so it specializes to the source
--   - encoding: graph G = (U, V, E) with positive edge weights → matrix a : U → V → ℝ, a ≥ 0, with E = {(i, j) | a i j > 0}; reason: a bijection between instances (a = w on E, 0 off E); pairs of weight 0 change no matching weight
-- source:
--   Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Lemma 8, p. 26 (PDF 27)

import Mathlib
import Definitions.hex_fb.hex_a6.Def_AssignmentGame_CoreLP_Game
import Definitions.hex_1b.hex_09.Def_FairCoreImputations_Basic

namespace FairCoreImputations

open Finset AssignmentGame.CoreLP

/-- Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Lemma 8,
p. 26 (PDF 27): let `C` be a component of `H₀` consisting of viable edges with
`|left(C)| = |right(C)|`. Then `C` is fundamental if and only if all its vertices are essential.

**Formalization Note.** As in Lemma 7: `C` is the component of `H₀` containing `x`, every
`H₀`-edge with an endpoint in `C` is viable, `left`/`right` as in Definition 17. -/
theorem lemma_8 {U V : Type*} [Fintype U] [Fintype V] (a : U → V → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (x : U ⊕ V)
    (hviable : ∀ e ∈ tightCore a, Sum.inl e.1 ∈ h0Component a x → IsViableEdge a e)
    (heq : (leftPart a (h0Component a x)).ncard = (rightPart a (h0Component a x)).ncard) :
    IsFundamentalComponent a (h0Component a x) ↔ ∀ y ∈ h0Component a x, IsEssential a y := by sorry

end FairCoreImputations
