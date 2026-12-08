-- Prove2me | Theorems.hex_12.hex_8f.Thm_HarrowThesis_Resources_lemma_1_36
-- name    : HarrowThesis.Resources.lemma_1_36
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:21:32.037819+00:00
-- url     : https://prove2.me/theorems/128fc2f8-f544-56be-b7b2-4588804e5dba
-- title:
--   Lemma 1.36 (Removal of o terms) — α + oγ ≥ β and zα ≥ γ for some z > 0 imply α ≥ β
-- statement:
--   For $\alpha,\beta,\gamma\in\mathcal R$: if $\alpha+o\gamma\ge\beta$ (Definition 1.33) and $z\alpha\ge\gamma$ for some real $z>0$, then $\alpha\ge\beta$.
--
--   Differences from the source:
--   - encoding: finite quantum systems A, B, … with density operators and quantum operations (QQ formalism, all spaces finite, p. 21) → finite types; states = PSD trace-one matrices; joint system AB = product type; operations = completely positive trace-preserving MatrixMap (Schrödinger picture); reason: every finite-dimensional Hilbert space with a basis is ℂ^X for a finite set X; same instances
--   - encoding: depth-ℓ resource = unordered collection; a protocol selects a permutation π (Definition 1.7); sequences (α_n)_{n≥1}; floors ⌊·⌋ → a list of finite resources; a protocol is built for the list order and Achieves allows any rearrangement L′ ~ L; sequences indexed from n = 0 (α_0 is data, referred to by (1.10) at n = 1 and by zα for zn < 1); Nat.floor and natural-number division; reason: choosing π is choosing the order of use, so the class of protocols is the same; same instances
--   - reading: "any integer k" in (1.11) and "there exists an integer k" in Definition 1.16 → k ≥ 1; reason: ⌊n/k⌋ and "k sequential uses" are meaningless for k ≤ 0; k = 0 in (1.11) would empty R
--   - reading: (1.6) "for every ζ1 ⊃ ω1, ζ2 := (E_A ⊗ E_B)ζ1 ⊃ ω2" → every state on A′₂B′₂ extending ω2 is mapped by E_A ⊗ E_B to an extension of ω1; reason: E_A ⊗ E_B : A′₂B′₂ → A′₁B′₁ can only act on states of A′₂B′₂; the printed direction does not type-check, and "valid simulation" means valid inputs of N2 are encoded into valid inputs of N1
--   - reading: η-validity ‖P̂_i(Ω) − ω_π(i)‖₁ ≤ η (Definition 1.7), with Ω the test state on A^rel B^rel only → the bound holds for every input state of A′B′ whose restriction to A^rel B^rel is Ω; reason: P_i also acts on the absolute inputs, so P̂_i(Ω) is determined only after fixing an extension of Ω; the book quantifies over extensions in (1.6) and Definition 1.12
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Lemma 1.36, p. 42

import Mathlib
import Definitions.hex_c3.hex_f6.Def_HarrowThesis_Resources_AsymRes

open scoped Matrix ComplexOrder MatrixMap Kronecker

namespace HarrowThesis.Resources

/-- **Lemma 1.36 (Removal of o terms)**, Harrow, *Applications of coherent classical communication and the Schur transform to quantum
information theory*, arXiv:quant-ph/0512255v1, p. 42. For `α, β, γ ∈ R`, if
`α + oγ ≥ β` and `zα ≥ γ` for some real `z > 0`, then `α ≥ β`. -/
theorem lemma_1_36 (α β γ : AsymRes) (hα : α.InR) (hβ : β.InR) (hγ : γ.InR)
    (h1 : α.GePlusO γ β) (h2 : ∃ z : ℝ, 0 < z ∧ (z • α).Ge γ) : α.Ge β := by sorry

end HarrowThesis.Resources
