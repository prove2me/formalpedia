-- Prove2me | Theorems.hex_2f.hex_0c.Thm_GradDynFPA_observation_1
-- name    : GradDynFPA.observation_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:54:44.189485+00:00
-- url     : https://prove2.me/theorems/2f0cca04-a446-585e-b2f6-f296a606d78a
-- title:
--   Observation 1 — h^{T_i} extends h^{S_i,ℓ} and is a Lipschitz-differentiable, tangential potential meeting the conditions of Theorem 3.2
-- statement:
--   For a player with action set $\alpha$ and $\emptyset \ne S \subsetneq A^\ell \subsetneq \alpha$, let $h^{S,\ell}(y) = -\frac{1}{2|A^\ell\setminus S|}\big(1 - \sum_{a \in A^\ell\setminus S} y(a)\big)^2 - \frac12\sum_{a \in S} y(a)^2$ on $\Delta(A^\ell)$ (the function (7) for the action set $A^\ell$). For $T = S \cup (\alpha \setminus A^\ell)$, the function $h^T$ of (7) on $\Delta(\alpha)$:
--   1. extends $h^{S,\ell}$: $h^T(\phi(y)) = h^{S,\ell}(y)$ for $y \in \Delta(A^\ell)$, $\phi$ the zero padding;
--   2. is Lipschitz-differentiable on $\Delta(\alpha)$;
--   3. is tangential on $\Delta(\alpha)$;
--   4. satisfies the condition of Theorem 3.2: $\partial h^T(y)/\partial y(a) = 0$ for every $a \in \alpha\setminus A^\ell$ at every point $y$ of the subsimplex $\Delta(A^\ell)$ (that is, $y \in \Delta(\alpha)$ with $y(a) = 0$ off $A^\ell$).
--
--   Differences from the source:
--   - reading: "such that the conditions of Theorem 3.2 are satisfied" (∂h^{Tᵢ}/∂xᵢ(aᵢ) = 0 for aᵢ ∈ Aᵢ \ Aˡᵢ) → the partials vanish at the points of the subsimplex Δ(Aˡ) only; reason: under the all-x reading the claim is false: ∂h^{Tᵢ}/∂xᵢ(aᵢ) = −xᵢ(aᵢ) ≠ 0 when xᵢ(aᵢ) > 0, since aᵢ ∈ Tᵢ; the subsimplex form is the one Theorem 3.2's proof uses (p. 35)
--   - encoding: player i with actions Aᵢ, h^{Sᵢ,ℓ}ᵢ : Δ(Aˡᵢ) → ℝ → one action set α; h^{S,ℓ} is hS on the subtype Aˡ with the set S; reason: same formula (7) on Δ(Aˡ)
--   - encoding: potentials $h : \times_i\Delta(A_i)\to\mathbb R$ with gradient $\nabla h$ (Definition 6) → real functions on the ambient space, differentiable at every point of the simplex (product), with the ambient gradient computed from the Fréchet derivative; reason: Definition 6 presupposes differentiability; every potential of the paper is a polynomial on the ambient space and the paper computes its ambient partial derivatives
-- source:
--   Mete Şeref Ahunbay, Weiqiang Zheng and Tao Lin, Gradient Dynamics in First-Price Auctions: Iterative Strategy Elimination via Cubic Potentials, arXiv:2606.05108v1, Observation 1, p. 15 (PDF 15); proof p. 16

import Mathlib
import Definitions.hex_d8.hex_c2.Def_GradDynFPA_mixedUtil
import Definitions.hex_ef.hex_53.Def_GradDynFPA_EliminatesViaPotential
import Definitions.hex_05.hex_3f.Def_GradDynFPA_gS

/-!
# Observation 1 — `h^{Tᵢ}` extends `h^{Sᵢ,ℓ}` and meets the conditions of Theorem 3.2

Ahunbay, Zheng and Lin, arXiv:2606.05108v1, Observation 1, p. 15 (PDF 15).
-/

namespace GradDynFPA

open Finset

/-- **Observation 1** (arXiv:2606.05108v1, p. 15). For a player with action set `α` and
`∅ ≠ S ⊊ Aˡ ⊊ α`, let `h^{S,ℓ}` be (7) on `Δ(Aˡ)`:
`h^{S,ℓ}(y) = −(1/(2|Aˡ \ S|))(1 − ∑_{a ∈ Aˡ \ S} y(a))² − (1/2) ∑_{a ∈ S} y(a)²` (here `hS` on the
subtype `Aˡ` with the set `S`). Then for `T = S ∪ (α \ Aˡ)`, the function `hᵀ` of (7) on `Δ(α)`
1. extends `h^{S,ℓ}`: `hᵀ(φ(y)) = h^{S,ℓ}(y)` for `y ∈ Δ(Aˡ)`, `φ` the zero padding;
2. is Lipschitz-differentiable on `Δ(α)`;
3. is tangential on `Δ(α)`;
4. satisfies the condition of Theorem 3.2: `∂hᵀ(y)/∂y(a) = 0` for every `a ∈ α \ Aˡ`, at every
   point `y` of the subsimplex `Δ(Aˡ)` (`y ∈ Δ(α)` with `y(a) = 0` for `a ∉ Aˡ`). -/
theorem observation_1 {α : Type*} [Fintype α] [DecidableEq α] (S Al : Finset α)
    (hSne : S.Nonempty) (hSAl : S ⊂ Al) (hAl : Al ⊂ univ) :
    (∀ y ∈ stdSimplex ℝ {a // a ∈ Al},
      hS (S ∪ (univ \ Al)) (padS Al y) = hS (univ.filter (fun b : {a // a ∈ Al} => b.1 ∈ S)) y) ∧
    LipschitzDifferentiableS (hS (S ∪ (univ \ Al))) ∧
    IsTangentialS (hS (S ∪ (univ \ Al))) ∧
    (∀ y ∈ stdSimplex ℝ α, (∀ a ∉ Al, y a = 0) →
      ∀ a ∉ Al, vgrad (hS (S ∪ (univ \ Al))) y a = 0) := by sorry

end GradDynFPA
