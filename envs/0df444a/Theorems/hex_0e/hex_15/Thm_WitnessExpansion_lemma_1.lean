-- Prove2me | Theorems.hex_0e.hex_15.Thm_WitnessExpansion_lemma_1
-- name    : WitnessExpansion.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:48:44.941896+00:00
-- url     : https://prove2.me/theorems/0e15168c-5aa4-528a-9c55-00a7552a24cd
-- title:
--   Lemma 1 — full support of the Haar measure of a compact subgroup
-- statement:
--   Let $G$ be a compact (closed) subgroup of the unitary group $U(D)$. Every nonempty open subset of $G$ — written $V\cap G$ with $V$ open in $U(D)$ — has strictly positive normalized Haar measure.
--
--   Differences from the source:
--   - generalization: G a compact subgroup of the free unitaries U_F → G any closed (compact) subgroup of U(D); reason: freeness is not used; a compact subgroup of U_F is a closed subgroup of U(D), so the Lean statement specializes to the source
--   - encoding: G a compact subgroup of U(D) → G : Subgroup (unitaryGroup D ℂ) with IsClosed G; reason: closed subgroups of the compact group U(D) are exactly its compact subgroups
--   - encoding: normalized Haar measure μ_G of the compact group G → haarProb G: Mathlib's Haar measure of the closure Ḡ normalized to mass 1, pushed forward to U(D); reason: every group of the paper is closed, so Ḡ = G; for a finite group it is the uniform average
--   - encoding: open subset of G (subspace topology) → V ∩ G with V open in U(D); reason: these are exactly the open subsets of G
-- source:
--   arXiv:2606.27105v1, Lemma 1, p. 22

import Mathlib
import Definitions.hex_c0.hex_7a.Def_WitnessExpansion_Framework

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion


/-- **Lemma 1** (full support of Haar measure), arXiv:2606.27105v1, p. 22. For a compact (closed)
subgroup `G` of the unitary group, every nonempty open subset of `G` has strictly positive
normalized Haar measure. An open subset of `G` (subspace topology) is `V ∩ G` with `V` open in
`U(D)`. -/
theorem lemma_1 {D : Type} [Fintype D] [DecidableEq D] (G : Subgroup (unitaryGroup D ℂ))
    (hG : IsClosed (G : Set (unitaryGroup D ℂ))) (V : Set (unitaryGroup D ℂ)) (hV : IsOpen V)
    (hne : (V ∩ (G : Set (unitaryGroup D ℂ))).Nonempty) :
    0 < haarProb G (V ∩ (G : Set (unitaryGroup D ℂ))) := by sorry

end WitnessExpansion
