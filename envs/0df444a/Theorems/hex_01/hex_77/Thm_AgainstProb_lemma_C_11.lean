-- Prove2me | Theorems.hex_01.hex_77.Thm_AgainstProb_lemma_C_11
-- name    : AgainstProb.lemma_C_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:46.065953+00:00
-- url     : https://prove2.me/theorems/0177b187-cf6a-54a5-a32c-137cfd144390
-- title:
--   Lemma C.11 — joint states spanned by product states give local tomography (corrected: local measurements assumed tomographically complete)
-- statement:
--   Let $(A,B,AB,\imath,E_AE_B)$ be a bipartite GPT system (Definition C.1, (C.5)-(C.6)) with $S_{AB}\subseteq\operatorname{span}(\imath(S_A,S_B))$ (C.29). The product rule (C.6) is required for states only. Suppose each of $A$ and $B$ has at least one measurement and its measurements form a tomographically complete set on its state space. Then the local measurements $\mathcal M_\otimes$ are tomographically complete on $S_{AB}$ (local tomography, Definition C.3).
--
--   Differences from the source:
--   - correction: no assumption on the measurements of A and B (the proof uses the map M_A : v ↦ (E(v))_{E∈E_A} over all effects) → for X ∈ {A, B}: X.meas nonempty and tomographically complete on S_X; reason: M⊗ only uses effects that occur in measurements; if A has only the measurement {1_A} (or none) and two states, M⊗ cannot separate ı(a₁,b) from ı(a₂,b) although S_AB ⊆ span(ı(S_A,S_B)) (counterexample); the premise is implicit in Definition C.4 calling δ on S_X a metric, and nonemptiness excludes the measurement-free case with a singleton S_X; excluded cases: systems whose measurements do not separate their states
--   - reading: "a GPT where for every bipartite system AB … satisfies local tomography" → one bipartite system: the hypothesis and conclusion for that AB; reason: the GPT statement is the conjunction of this one over all bipartite systems
--   - generalization: the product effect E_AE_B of (C.6), (E_AE_B)(ω_Aω_B) = E_A(ω_A)E_B(ω_B), where (C.5) lets ω_A, ω_B range over V_A, V_B → a chosen product-effect map peff with the rule (C.6) assumed only for states ω_A ∈ S_A, ω_B ∈ S_B (IsCompositeOnStates); reason: the hypothesis is implied by (C.6) read for all vectors and is (C.6) read for states, so the lemma specializes to either reading; by bilinearity the rule extends to span(S_A) × span(S_B), which is all the proof uses on S_AB ⊆ span(ı(S_A, S_B))
-- source:
--   arXiv:2601.18872v2, Lemma C.11, p. 36

import Mathlib
import Definitions.hex_5b.hex_53.Def_AgainstProb_GPT

open QAlgorithms.Papers.Independent.Next46.P02 Filter Topology
open scoped ENNReal InnerProductSpace

namespace AgainstProb

/-- Lemma C.11 (arXiv:2601.18872v2, p. 36), with an explicit premise: for a bipartite GPT system
whose joint states are linear combinations of product states, `S_AB ⊆ span(ı(S_A, S_B))` (C.29),
the local measurements `M⊗` are tomographically complete on `S_AB` (local tomography,
Definition C.3), provided each of `A`, `B` has a measurement and its measurements are
tomographically complete on its state space. The product rule (C.6) is assumed on states only. -/
theorem lemma_C_11 (X : GPTBipartite) (hX : X.IsCompositeOnStates)
    (hspan : X.AB.S ⊆ Submodule.span ℝ (Set.image2 (fun a b => X.ι a b) X.A.S X.B.S))
    (hA : X.A.meas.Nonempty ∧ X.A.TomComplete X.A.meas)
    (hB : X.B.meas.Nonempty ∧ X.B.TomComplete X.B.meas) :
    X.AB.TomComplete X.localMeas := by sorry

end AgainstProb
