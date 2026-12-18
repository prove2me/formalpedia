-- Prove2me | Theorems.hex_05.hex_38.Thm_GradDynFPA_lemma_D_2
-- name    : GradDynFPA.lemma_D_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:55:19.35306+00:00
-- url     : https://prove2.me/theorems/053877d7-2f8b-5866-8160-4b65ef220c95
-- title:
--   Lemma D.2 — the rate of change of an extended IEPP potential has a multilinear minorant on the whole strategy space
-- statement:
--   Let $S_i \subseteq A_i$ (the action sets $A^\ell_i$ of an iteration of Algorithm 1) and let $h : \times_i \mathbb R^{S_i} \to \mathbb R$ eliminate $(E_i)_i$, $E_i \subseteq S_i$, via a potential proof in the subgame $(N, (S_i), (u_i|))$ (Definition 7). Let $\hat h : \times_i \mathbb R^{A_i} \to \mathbb R$ extend $h$ ($\hat h(\phi(y)) = h(y)$ on $\times_i \Delta(S_i)$, $\phi$ the zero padding), be Lipschitz-differentiable and tangential on $X$, and satisfy $\partial\hat h(x)/\partial x_i(a_i) = 0$ for $a_i \in A_i \setminus S_i$ at the points $x$ of $\times_i\Delta(S_i)$. Let $W \ge 0$ be a Lipschitz modulus on $X$ of the rate of change $x \mapsto \sum_i \langle \nabla_i \hat h(x), \nabla_i u_i(x)\rangle$. Then for every $x \in X$,
--   $$\sum_i \langle \nabla_i\hat h(x), \nabla_i u_i(x)\rangle \ \ge\ \sum_{a \in A}\Big(\prod_j x_j(a_j)\Big)\Big[\mathbb I[\exists i, a_i \in E_i] - \sum_i 2W\,\mathbb I[a_i \notin S_i]\Big].$$
--
--   Differences from the source:
--   - generalization: ∂ĥ(x)/∂xᵢ(aᵢ) = 0 for aᵢ ∈ Aᵢ \ Aˡᵢ (no domain stated) → the partials vanish at the points of the product of subsimplices ×ᵢ Δ(Aˡᵢ) only; reason: the proof uses the condition only at x⁰ ∈ ×ᵢ Δ(Aˡᵢ) (p. 35); the weaker hypothesis covers more extensions
--   - generalization: hˡ "in Algorithm 1" → any subgame Sᵢ ⊆ Aᵢ and any h eliminating Eᵢ ⊆ Sᵢ via a potential proof in it; reason: the proof uses only Definition 7 in Γˡ; every iteration of every IEPP run is an instance
--   - reading: W^{ĥˡ}, the Lipschitz modulus of the rate of change (Lemma D.1) → any W ≥ 0 with |rate(x) − rate(y)| ≤ W‖x − y‖ on X (Euclidean norm); reason: the proof uses only this inequality; Lemma D.1 (quoted from [3]) shows such a W exists
--   - encoding: hˡ : ×ᵢ Δ(Aˡᵢ) → ℝ extends to ĥˡ (Remark 1) → ĥ(pad y) = h(y) for y in the subgame's product of simplices; reason: Remark 1's embedding is the zero padding
--   - encoding: potentials $h : \times_i\Delta(A_i)\to\mathbb R$ with gradient $\nabla h$ (Definition 6) → real functions on the ambient space, differentiable at every point of the simplex (product), with the ambient gradient computed from the Fréchet derivative; reason: Definition 6 presupposes differentiability; every potential of the paper is a polynomial on the ambient space and the paper computes its ambient partial derivatives
-- source:
--   Mete Şeref Ahunbay, Weiqiang Zheng and Tao Lin, Gradient Dynamics in First-Price Auctions: Iterative Strategy Elimination via Cubic Potentials, arXiv:2606.05108v1, Lemma D.2, p. 34 (PDF 34); proof pp. 34–36

import Mathlib
import Definitions.hex_d8.hex_c2.Def_GradDynFPA_mixedUtil
import Definitions.hex_ef.hex_53.Def_GradDynFPA_EliminatesViaPotential

/-!
# Lemma D.2 — a multilinear minorant of an extended potential's rate of change

Ahunbay, Zheng and Lin, arXiv:2606.05108v1, Lemma D.2, p. 34 (PDF 34); proof pp. 34–36.
-/

namespace GradDynFPA

open Finset

/-- **Lemma D.2** (arXiv:2606.05108v1, p. 34). Consider a step of Algorithm 1 (IEPP): the subgame
`Γˡ` in which each player `i` is restricted to `Aˡᵢ = S i ⊆ Aᵢ`, and `hˡ : ×ᵢ ℝ^{Aˡᵢ} → ℝ` eliminating
`A'ˡᵢ = E i ⊆ Aˡᵢ` via a potential proof in `Γˡ` (Definition 7 in the subgame). Suppose `hˡ` extends
to `ĥˡ : ×ᵢ ℝ^{Aᵢ} → ℝ` (`ĥˡ(φ(y)) = hˡ(y)` for `y ∈ ×ᵢ Δ(Aˡᵢ)`, `φ` the zero padding of Remark 1)
that is Lipschitz-differentiable and tangential on `X = ×ᵢ Δ(Aᵢ)` and satisfies
`∂ĥˡ(x)/∂xᵢ(aᵢ) = 0` for `aᵢ ∈ Aᵢ \ Aˡᵢ` at the points `x` of the product of subsimplices
`×ᵢ Δ(Aˡᵢ)`. Let `W ≥ 0` be a Lipschitz modulus on `X` of the rate of change
`x ↦ ∑ᵢ ⟨∇ᵢĥˡ(x), ∇ᵢuᵢ(x)⟩`. Then for every `x ∈ X`,
`∑ᵢ ⟨∇ᵢĥˡ(x), ∇ᵢuᵢ(x)⟩ ≥ ∑_a (∏ⱼ xⱼ(aⱼ)) [𝕀[∃ i, aᵢ ∈ A'ˡᵢ] − ∑ᵢ 2W 𝕀[aᵢ ∉ Aˡᵢ]]`. -/
theorem lemma_D_2 {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ i, A i) → ℝ)
    (S E : ∀ i, Finset (A i)) (h : Profile (fun i => {a // a ∈ S i}) → ℝ)
    (hh : Profile A → ℝ)
    (hES : ∀ i, E i ⊆ S i)
    (helim : EliminatesViaPotential (subUtil u S)
      (fun i => univ.filter (fun b : {a // a ∈ S i} => b.1 ∈ E i)) h)
    (hext : ∀ y ∈ mixedProfiles (fun i => {a // a ∈ S i}), hh (pad S y) = h y)
    (hlip : LipschitzDifferentiableP hh) (htan : IsTangentialP hh)
    (hzero : ∀ x ∈ mixedProfiles A, (∀ i, ∀ a ∉ S i, x i a = 0) →
      ∀ i, ∀ a ∉ S i, pgrad hh x i a = 0)
    (W : ℝ) (hW0 : 0 ≤ W)
    (hW : ∀ x ∈ mixedProfiles A, ∀ y ∈ mixedProfiles A,
      |rate u hh x - rate u hh y| ≤ W * pl2 (x - y)) :
    ∀ x ∈ mixedProfiles A,
      ∑ a : (∀ j, A j), (∏ j, x j (a j)) *
          ((if ∃ i, a i ∈ E i then 1 else 0) - ∑ i, 2 * W * (if a i ∉ S i then 1 else 0)) ≤
        rate u hh x := by sorry

end GradDynFPA
