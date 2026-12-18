-- Prove2me | Theorems.hex_32.hex_35.Thm_AntiSymCheap_lemma_11
-- name    : AntiSymCheap.lemma_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:36.805025+00:00
-- url     : https://prove2.me/theorems/3235544c-8a40-5bf9-b34f-06e880ea98dc
-- title:
--   Lemma 11: $\Pi^S_{\rm anti}|\psi\rangle=|\psi\rangle$ iff the qudits of $\psi$ in $S$ are in the $(1,\dots,1)$-isotypic component
-- statement:
--   For every $|\psi\rangle$ on $n$ qudits and every subset $S$ of qudits, the following are equivalent:
--   - $\Pi^S_{\rm anti}|\psi\rangle=|\psi\rangle$;
--   - the qudits of $\psi$ in $S$ are in the $(1,1,\dots,1)$-isotypic component, i.e. the projector onto the isotypic component of the one-column partition of $|S|$, acting on the qudits of $S$, fixes $\psi$.
--
--   Differences from the source:
--   - encoding: qudits numbered 1, …, n → qudits numbered 0, …, n−1 (Fin n); reason: Lean convention; every instance is the same
--   - generalization: "for any state |ψ⟩" → for every vector ψ; reason: both sides are linear conditions; unit vectors are a special case
--   - encoding: "the qudits of |ψ⟩ in S are in the (1, …, 1)-isotypic component" (p. 17: projecting those qudits leaves ψ unchanged) → ∃ μ ⊢ |S| with one column such that the isotypic projector of μ on the qudits of S (permutations of S acting on S in increasing order) fixes ψ; reason: the one-column partition of |S| is unique, so ∃ is the same as naming it; for |S| > d its projector is 0
-- source:
--   arXiv:2610.06737v1, Lemma 11, p. 17

import Mathlib
import Definitions.hex_75.hex_6e.Def_AntiSymCheap_SchurWeyl

/-!
# Lemma 11

arXiv:2610.06737v1, Lemma 11, p. 17.
-/

noncomputable section

open scoped Matrix BigOperators

namespace AntiSymCheap

open QAlgorithms QAlgorithms.Schur

/-- Lemma 11 (p. 17): for every `|ψ⟩` on `n` qudits and every subset `S` of qudits,
`Π^S_anti|ψ⟩ = |ψ⟩` if and only if the qudits of `|ψ⟩` in `S` are in the
`(1, 1, …, 1)`-isotypic component. -/
theorem lemma_11 (d n : ℕ) (S : Finset (Fin n)) (ψ : Vec d n) :
    antiProjOn d S *ᵥ ψ = ψ ↔ InColumnIsotypic d S ψ := by sorry

end AntiSymCheap
