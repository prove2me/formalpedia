-- Prove2me | Theorems.hex_0a.hex_90.Thm_GradDynFPA_proposition_4_3
-- name    : GradDynFPA.proposition_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:56:43.32383+00:00
-- url     : https://prove2.me/theorems/0a90632e-2f1f-5b1f-aa14-137de02497f2
-- title:
--   Proposition 4.3 (corrected: c satisfies the conditions of Theorem 4.1) — g^{T_i,d} extends g^{S_i,c,ℓ} and meets the conditions of Theorem 3.2
-- statement:
--   For a player with action set $\alpha$ and $S \subsetneq A^\ell \subseteq \alpha$, let $c \in \mathbb R^{A^\ell}$ satisfy (1) $c(a) = 0$ for $a \in S$, (2) $\sum_{a \in A^\ell} c(a) = 0$, (3) $c(a) \in [-2/(|A^\ell\setminus S| + 1), 1]$ for $a \in A^\ell\setminus S$, and let $g^{S,c,\ell}(y) = (1 - c^Ty)\big[-\frac{1}{2|A^\ell\setminus S|}(1 - \sum_{a \in A^\ell\setminus S} y(a))^2 - \frac12\sum_{a \in S}y(a)^2\big]$ on $\Delta(A^\ell)$. Let $T = S \cup (\alpha\setminus A^\ell)$ and let $d \in \mathbb R^\alpha$ equal $c$ on $A^\ell$ and $0$ elsewhere. Then $g^{T,d}$:
--   1. extends $g^{S,c,\ell}$: $g^{T,d}(\phi(y)) = g^{S,c,\ell}(y)$ for $y \in \Delta(A^\ell)$, $\phi$ the zero padding;
--   2. is Lipschitz-differentiable on $\Delta(\alpha)$;
--   3. is tangential on $\Delta(\alpha)$;
--   4. satisfies $\partial g^{T,d}(y)/\partial y(a) = 0$ for every $a \in \alpha\setminus A^\ell$ at every point $y$ of the subsimplex $\Delta(A^\ell)$ (the condition of Theorem 3.2).
--
--   Differences from the source:
--   - correction: no condition on c → c satisfies Theorem 4.1's conditions (1)–(3) relative to (Aˡ, S); reason: without them g^{T,d} need not be tangential: Aˡ = α = {s, a, b}, S = {s}, c = (0, −1, 1) give at y = e_s, h^S(e_s) = −3/4 and ∂g/∂y(a) = 1/2 − 3/4 < 0 while y(a) = 0; the proof (D.4, p. 37) obtains tangentiality from Theorem 4.1, which needs (1)–(3), and these are equivalent to d satisfying them relative to (α, T)
--   - reading: "extension of h^{Sᵢ,c,ℓ}ᵢ" → extension of g^{Sᵢ,c,ℓ}ᵢ; reason: typo: h^{S,c,ℓ} is not defined; the statement defines g^{S,c,ℓ} and D.4 proves g^{T,d}(y) = g^{S,c}(x)
--   - reading: Sᵢ ⊂ Aˡᵢ ⊂ Aᵢ → S ⊊ Aˡ ⊆ α; reason: S = Aˡ makes |Aˡ \ S| = 0 in (7); Proposition 5.2 applies the result with Aˡ₂ = B₂, the whole bid set
--   - reading: the statement claims a Lipschitz-differentiable and tangential extension → also claims (4), the vanishing partials outside Aˡ on the subsimplex; reason: the sentence before the statement says the cubic potentials "satisfy the conditions of Theorem 3.2" (p. 19) and D.4 proves it (p. 37)
--   - encoding: potentials $h : \times_i\Delta(A_i)\to\mathbb R$ with gradient $\nabla h$ (Definition 6) → real functions on the ambient space, differentiable at every point of the simplex (product), with the ambient gradient computed from the Fréchet derivative; reason: Definition 6 presupposes differentiability; every potential of the paper is a polynomial on the ambient space and the paper computes its ambient partial derivatives
-- source:
--   Mete Şeref Ahunbay, Weiqiang Zheng and Tao Lin, Gradient Dynamics in First-Price Auctions: Iterative Strategy Elimination via Cubic Potentials, arXiv:2606.05108v1, Proposition 4.3, p. 19 (PDF 19); proof in Appendix D.4, p. 37

import Mathlib
import Definitions.hex_d8.hex_c2.Def_GradDynFPA_mixedUtil
import Definitions.hex_ef.hex_53.Def_GradDynFPA_EliminatesViaPotential
import Definitions.hex_05.hex_3f.Def_GradDynFPA_gS

/-!
# Proposition 4.3 — `g^{Tᵢ,d}` extends `g^{Sᵢ,c,ℓ}` and meets the conditions of Theorem 3.2

Ahunbay, Zheng and Lin, arXiv:2606.05108v1, Proposition 4.3, p. 19 (PDF 19); proof in
Appendix D.4, p. 37.
-/

namespace GradDynFPA

open Finset

/-- **Proposition 4.3** (arXiv:2606.05108v1, p. 19), corrected: the conditions of Theorem 4.1 on `c`
are added. For a player with action set `α` and `S ⊊ Aˡ ⊆ α`, let `c ∈ ℝ^{Aˡ}` satisfy
(1) `c(a) = 0` for `a ∈ S`, (2) `∑_{a ∈ Aˡ} c(a) = 0`, (3) `c(a) ∈ [−2/(|Aˡ \ S| + 1), 1]` for
`a ∈ Aˡ \ S`, and let `g^{S,c,ℓ}(y) = (1 − cᵀy) h^{S,ℓ}(y)` on `Δ(Aˡ)` (`gS` on the subtype `Aˡ`).
Let `T = S ∪ (α \ Aˡ)` and `d ∈ ℝ^α` equal to `c` on `Aˡ` and `0` otherwise. Then `g^{T,d}`
1. extends `g^{S,c,ℓ}`: `g^{T,d}(φ(y)) = g^{S,c,ℓ}(y)` for `y ∈ Δ(Aˡ)`;
2. is Lipschitz-differentiable on `Δ(α)`;
3. is tangential on `Δ(α)`;
4. satisfies `∂g^{T,d}(y)/∂y(a) = 0` for every `a ∈ α \ Aˡ` at every point `y` of `Δ(Aˡ)`. -/
theorem proposition_4_3 {α : Type*} [Fintype α] [DecidableEq α] (S Al : Finset α)
    (hSAl : S ⊂ Al) (c : {a // a ∈ Al} → ℝ)
    (hc1 : ∀ b : {a // a ∈ Al}, b.1 ∈ S → c b = 0)
    (hc2 : ∑ b, c b = 0)
    (hc3 : ∀ b : {a // a ∈ Al}, b.1 ∉ S →
      -2 / (((Al \ S).card : ℝ) + 1) ≤ c b ∧ c b ≤ 1) :
    (∀ y ∈ stdSimplex ℝ {a // a ∈ Al},
      gS (S ∪ (univ \ Al)) (padS Al c) (padS Al y) =
        gS (univ.filter (fun b : {a // a ∈ Al} => b.1 ∈ S)) c y) ∧
    LipschitzDifferentiableS (gS (S ∪ (univ \ Al)) (padS Al c)) ∧
    IsTangentialS (gS (S ∪ (univ \ Al)) (padS Al c)) ∧
    (∀ y ∈ stdSimplex ℝ α, (∀ a ∉ Al, y a = 0) →
      ∀ a ∉ Al, vgrad (gS (S ∪ (univ \ Al)) (padS Al c)) y a = 0) := by sorry

end GradDynFPA
