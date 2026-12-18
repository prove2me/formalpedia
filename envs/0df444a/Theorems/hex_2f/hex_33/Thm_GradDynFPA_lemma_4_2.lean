-- Prove2me | Theorems.hex_2f.hex_33.Thm_GradDynFPA_lemma_4_2
-- name    : GradDynFPA.lemma_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:55:07.438494+00:00
-- url     : https://prove2.me/theorems/2f33899d-384d-5bb5-bb1a-4033b3de8f8f
-- title:
--   Lemma 4.2 — the rate of change of the cubic potential g_i^{S_i,c} in the form of deviations (15)
-- statement:
--   In the mixed extension of a finite normal-form game, let $i$ be a player, $S_i \subsetneq A_i$, and $c \in \mathbb R^{A_i}$ with $c(a_i) = 0$ for $a_i \in S_i$; let $g_i^{S_i,c}(x_i) = h^{S_i}(x_i)(1 - c^Tx_i)$. For every mixed-strategy profile $x \in X$ with $\sum_{a_i \in S_i} x_i(a_i) > 0$,
--   $$\big\langle \nabla_i g_i^{S_i,c}(x_i), \nabla_i u_i(x)\big\rangle = \sum_{a_{-i}}\sum_{a_i \in S_i}\Big(\prod_j x_j(a_j)\Big)\Big[\sum_{a'_i \in A_i\setminus S_i} u_i(a'_i, a_{-i})\Big(\frac{1 - c^Tx_i}{|A_i\setminus S_i|} - \frac{c(a'_i)\,h^{S_i}(x_i)}{\sum_{a''_i \in S_i} x_i(a''_i)}\Big) - u_i(a)(1 - c^Tx_i)\Big]. \qquad (15)$$
--
--   Differences from the source:
--   - generalization: g^{S,c} with 𝟏ᵀc = 0 and c(a) = 0 on S (Section 4, p. 17) → any c with c(a) = 0 on Sᵢ; 𝟏ᵀc = 0 is not assumed; reason: the derivation (Appendix D.3, pp. 36–37) never uses 𝟏ᵀc = 0; every c of Section 4 is an instance
--   - encoding: sum over a₋ᵢ ∈ A₋ᵢ and aᵢ ∈ Sᵢ; uᵢ(a'ᵢ, a₋ᵢ) → sum over the outcomes a with aᵢ ∈ Sᵢ; uᵢ(update a i a'ᵢ); reason: same terms
--   - encoding: potentials $h : \times_i\Delta(A_i)\to\mathbb R$ with gradient $\nabla h$ (Definition 6) → real functions on the ambient space, differentiable at every point of the simplex (product), with the ambient gradient computed from the Fréchet derivative; reason: Definition 6 presupposes differentiability; every potential of the paper is a polynomial on the ambient space and the paper computes its ambient partial derivatives
-- source:
--   Mete Şeref Ahunbay, Weiqiang Zheng and Tao Lin, Gradient Dynamics in First-Price Auctions: Iterative Strategy Elimination via Cubic Potentials, arXiv:2606.05108v1, Lemma 4.2, p. 18 (PDF 18); proof in Appendix D.3, pp. 36–37

import Mathlib
import Definitions.hex_d8.hex_c2.Def_GradDynFPA_mixedUtil
import Definitions.hex_ef.hex_53.Def_GradDynFPA_EliminatesViaPotential
import Definitions.hex_05.hex_3f.Def_GradDynFPA_gS

/-!
# Lemma 4.2 — the rate of change of the cubic potential in the form of deviations (15)

Ahunbay, Zheng and Lin, arXiv:2606.05108v1, Lemma 4.2, p. 18 (PDF 18); proof in Appendix D.3,
pp. 36–37.
-/

namespace GradDynFPA

open Finset

/-- **Lemma 4.2** (arXiv:2606.05108v1, p. 18). In the mixed extension of a finite normal-form game,
let `i` be a player, `Sᵢ ⊊ Aᵢ`, and `c ∈ ℝ^{Aᵢ}` with `c(aᵢ) = 0` for `aᵢ ∈ Sᵢ`, and let
`gᵢ^{Sᵢ,c}(xᵢ) = h^{Sᵢ}(xᵢ)(1 − cᵀxᵢ)`. For every mixed-strategy profile `x ∈ X` with
`∑_{aᵢ ∈ Sᵢ} xᵢ(aᵢ) > 0`, the rate of change `⟨∇ᵢgᵢ^{Sᵢ,c}(xᵢ), ∇ᵢuᵢ(x)⟩` equals (15):
`∑_{a₋ᵢ} ∑_{aᵢ ∈ Sᵢ} (∏ⱼ xⱼ(aⱼ)) [∑_{a'ᵢ ∈ Aᵢ \ Sᵢ} uᵢ(a'ᵢ, a₋ᵢ) ((1 − cᵀxᵢ)/|Aᵢ \ Sᵢ| −
c(a'ᵢ) h^{Sᵢ}(xᵢ)/∑_{a''ᵢ ∈ Sᵢ} xᵢ(a''ᵢ)) − uᵢ(a)(1 − cᵀxᵢ)]`. -/
theorem lemma_4_2 {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ i, A i) → ℝ) (i : ι)
    (S : Finset (A i)) (hS' : S ⊂ univ) (c : A i → ℝ) (hc : ∀ a ∈ S, c a = 0)
    (x : Profile A) (hx : x ∈ mixedProfiles A) (hpos : 0 < ∑ a ∈ S, x i a) :
    dotp (vgrad (gS S c) (x i)) (utilGrad u i x) =
      ∑ a ∈ univ.filter (fun a : (∀ j, A j) => a i ∈ S), (∏ j, x j (a j)) *
        (∑ a' ∈ univ \ S, u i (Function.update a i a') *
            ((1 - ∑ b, c b * x i b) / ((univ \ S).card : ℝ) -
              c a' * hS S (x i) / ∑ b ∈ S, x i b) -
          u i a * (1 - ∑ b, c b * x i b)) := by sorry

end GradDynFPA
