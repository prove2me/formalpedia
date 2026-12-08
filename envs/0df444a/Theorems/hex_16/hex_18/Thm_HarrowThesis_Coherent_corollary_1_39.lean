-- Prove2me | Theorems.hex_16.hex_18.Thm_HarrowThesis_Coherent_corollary_1_39
-- name    : HarrowThesis.Coherent.corollary_1_39
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:39:56.081702+00:00
-- url     : https://prove2.me/theorems/1618ebbb-4173-5347-9a8c-3b7d14e63a2f
-- title:
--   Corollary 1.39 — if α ≥ [c c] and β is pure, α + R[c c] ≥ β can be derandomized to α ≥ β
-- statement:
--   Let $\alpha,\beta\in\mathcal R$ and $R>0$, with $\alpha\ge[c\,c]$ and $\beta$ pure (every finite resource of every $\beta_n$ is an isometry; for a static resource, a pure state). If $\alpha+R\,[c\,c]\ge\beta$, then $\alpha\ge\beta$.
--
--   Differences from the source:
--   - reading: "α" and "β" (resources) → α.InR and β.InR; reason: §1.3 states its inequalities for resources in R (Lemmas 1.36–1.38 and Definition 1.16 are about R)
--   - reading: "β is pure" → β.IsPure: every finite resource of every β_n is an isometry ρ ↦ VρV† (a pure state, for a static resource); reason: p. 35 calls isometries "pure resources", and the proof of Corollary 1.39 uses that a pure output makes Eq. (1.9) automatic
--   - reading: "α + R[c c] ≥ β can always be derandomized to α ≥ β" → the implication (α + R • rbit).Ge β → α.Ge β; reason: the corollary's content is that α ≥ β follows; "derandomized" names the removal of R[c c] from the input
--   - encoding: the rate R of R[c → c : τ], R[c → c], R[c c] (a real number, nonnegative) → 0 < R; reason: multiplication of resources is defined only by positive reals (Definition 1.20, p. 37), so R = 0 has no meaning in the source
--   - encoding: finite quantum systems A, B, … with density operators and quantum operations (QQ formalism, all spaces finite, p. 21) → finite types; states = PSD trace-one matrices; joint system AB = product type; operations = completely positive trace-preserving MatrixMap (Schrödinger picture); reason: every finite-dimensional Hilbert space with a basis is ℂ^X for a finite set X; same instances
--   - encoding: depth-ℓ resource = unordered collection; a protocol selects a permutation π (Definition 1.7); sequences (α_n)_{n≥1}; floors ⌊·⌋ → a list of finite resources; a protocol is built for the list order and Achieves allows any rearrangement L′ ~ L; sequences indexed from n = 0 (α_0 is data, referred to by (1.10) at n = 1 and by zα for zn < 1); Nat.floor and natural-number division; reason: choosing π is choosing the order of use, so the class of protocols is the same; same instances
--   - reading: "any integer k" in (1.11) and "there exists an integer k" in Definition 1.16 → k ≥ 1; reason: ⌊n/k⌋ and "k sequential uses" are meaningless for k ≤ 0; k = 0 in (1.11) would empty R
--   - reading: (1.6) "for every ζ1 ⊃ ω1, ζ2 := (E_A ⊗ E_B)ζ1 ⊃ ω2" → every state on A′₂B′₂ extending ω2 is mapped by E_A ⊗ E_B to an extension of ω1; reason: E_A ⊗ E_B : A′₂B′₂ → A′₁B′₁ can only act on states of A′₂B′₂; the printed direction does not type-check, and "valid simulation" means valid inputs of N2 are encoded into valid inputs of N1
--   - reading: η-validity ‖P̂_i(Ω) − ω_π(i)‖₁ ≤ η (Definition 1.7), with Ω the test state on A^rel B^rel only → the bound holds for every input state of A′B′ whose restriction to A^rel B^rel is Ω; reason: P_i also acts on the absolute inputs, so P̂_i(Ω) is determined only after fixing an extension of Ω; the book quantifies over extensions in (1.6) and Definition 1.12
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Corollary 1.39, p. 43

import Mathlib
import Definitions.hex_0e.hex_6a.Def_HarrowThesis_Coherent_Decoupled

open scoped Matrix ComplexOrder MatrixMap

namespace HarrowThesis.Coherent

/-- **Corollary 1.39**, Harrow, *Applications of coherent classical communication and the Schur
transform to quantum information theory*, arXiv:quant-ph/0512255v1, p. 43. If `α ≥ [c c]` and `β`
is pure (all its finite resources are isometries or pure states), then `α + R [c c] ≥ β`
(rate `R > 0`) can always be derandomized to `α ≥ β`. -/
theorem corollary_1_39 (α β : AsymRes) (R : ℝ) (hα : α.InR) (hβ : β.InR) (hR : 0 < R)
    (hαc : α.Ge rbit) (hpure : β.IsPure) (h : (α + R • rbit).Ge β) : α.Ge β := by sorry

end HarrowThesis.Coherent
