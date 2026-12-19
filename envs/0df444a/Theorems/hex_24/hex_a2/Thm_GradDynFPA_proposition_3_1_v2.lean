-- Prove2me | Theorems.hex_24.hex_a2.Thm_GradDynFPA_proposition_3_1_v2
-- name    : GradDynFPA.proposition_3_1_v2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-18T16:26:09.436567+00:00
-- url     : https://prove2.me/theorems/24a2d469-1170-5571-85ac-83a2aea1c531
-- title:
--   Proposition 3.1 — a block-separable potential satisfying (11) bounds the time-average probability of the eliminated actions
-- statement:
--   With the partition, block potentials $h_\beta$ and constants $G_\beta$, $L_\beta \ge 0$, $G_i$ of Proposition 2.2, let $A'_i \subseteq A_i$ be any action sets and suppose $h(x) = \sum_\beta h_\beta(x_{N_\beta})$ satisfies (11): $\sum_i \langle \nabla_i h(x), \nabla_i u_i(x)\rangle \ge \sum_a \big(\prod_j x_j(a_j)\big)\mathbb I[\exists i, a_i \in A'_i]$ for all $x \in X$. Then for every $T \ge 1$ and every run in which $N_*$ plays arbitrarily and each $N_\beta$ runs online gradient ascent with common positive non-increasing step sizes $(\eta_{\beta t})$, the time-average distribution $\sigma$ satisfies
--   $$\sum_{a \in A}\sigma(a)\,\mathbb I[\exists i, a_i \in A'_i] \le \sum_{\beta \in I}\frac1T\Big(\frac{1}{\eta_{\beta T}} + \sum_{t=1}^T \eta_{\beta t}\Big)\Big(2|N_\beta|G_\beta + 2L_\beta\Big(\sum_{i \in N_\beta}G_i\Big)^2\Big). \qquad (12)$$
--
--   Differences from the source:
--   - reading: h(x) = ∑_{α∈I} h(x_{N_α}) and the constants N_α, G_h, L_h in (6)/(12) → h = ∑_β h_β(x_{N_β}); |N_β| the block's cardinality; G_β ≥ ‖∇h_β‖ on ×_{i∈N_β} Xᵢ and L_β a Lipschitz modulus of ∇h_β, per block; reason: the unsubscripted h, G_h, L_h are the block functions' constants of Proposition 2.1 (p. 9) applied to each block
--   - encoding: Gᵢ ≥ 0 any bound on ‖∇ᵢuᵢ‖ (Proposition 2.1, p. 9) → Gᵢ ≥ ‖∇ᵢuᵢ(x)‖ for all x ∈ X, ambient gradient (3); reason: the gradient used in the update; Gᵢ ≥ 0 follows
--   - encoding: a partition N = N* ∪ ⋃_{α∈I} N_α for some index set I → blk : ι → Option I with I finite (none = N*); reason: the player set is finite, so only finitely many blocks are non-empty; an empty block contributes 0 to the bound
--   - encoding: non-increasing step sizes (p. 7) → positive and non-increasing on t = 1, …, T; reason: 1/η_T appears in every bound, so positivity is implicit; only the T periods enter
--   - encoding: players outside the learning blocks choose mixed strategies arbitrarily, the first iterate is arbitrary → the statement quantifies over every sequence of profiles in X satisfying the OGA recursion for the learners on t = 1, …, T; reason: covers adaptive play of the other players and every initial point
--   - encoding: potentials $h : \times_i\Delta(A_i)\to\mathbb R$ with gradient $\nabla h$ (Definition 6) → real functions on the ambient space, differentiable at every point of the simplex (product), with the ambient gradient computed from the Fréchet derivative; reason: Definition 6 presupposes differentiability; every potential of the paper is a polynomial on the ambient space and the paper computes its ambient partial derivatives
--   - encoding: $L_h$ "the Lipschitz modulus of $\nabla h$" (p. 10) → an explicit hypothesis $L_\beta \ge 0$ for every block; reason: a Lipschitz modulus is non-negative, but when a block's product of simplices is a single point the Lipschitz inequality alone holds for every real $L_\beta$, including negative ones, which makes the right-hand side of (12) negative
--
--   **Formalization Note.** This statement supersedes `GradDynFPA.proposition_3_1`, which omitted $L_\beta \ge 0$ and was disproved by exactly that degenerate case (one player, one action, $L_\beta=-1$). Nothing else is changed.
-- source:
--   Mete Şeref Ahunbay, Weiqiang Zheng and Tao Lin, Gradient Dynamics in First-Price Auctions: Iterative Strategy Elimination via Cubic Potentials, arXiv:2606.05108v1, Proposition 3.1, p. 13 (PDF 13)

import Mathlib
import Definitions.hex_d8.hex_c2.Def_GradDynFPA_mixedUtil
import Definitions.hex_ef.hex_53.Def_GradDynFPA_EliminatesViaPotential
import Definitions.hex_13.hex_f2.Def_GradDynFPA_IsOGARun

/-!
# Proposition 3.1 — the Lyapunov condition (11) bounds the time-average probability of `A'`

Ahunbay, Zheng and Lin, arXiv:2606.05108v1, Proposition 3.1, p. 13 (PDF 13).
-/

namespace GradDynFPA

open Finset

/-- **Proposition 3.1** (arXiv:2606.05108v1, p. 13). With the partition, block potentials and
constants of Proposition 2.2, let `A'ᵢ ⊆ Aᵢ` be any action sets and suppose that
`h(x) = ∑_β h_β(x_{N_β})` satisfies (11):
`∑ᵢ ⟨∇ᵢh(x), ∇ᵢuᵢ(x)⟩ ≥ ∑_a (∏ⱼ xⱼ(aⱼ)) 𝕀[∃ i, aᵢ ∈ A'ᵢ]` on `X`. Then for every `T ≥ 1` and every
run in which `N*` plays arbitrarily and each block runs online gradient ascent with its own common
positive non-increasing step sizes, the time-average distribution `σ` satisfies (12):
`∑_a σ(a) 𝕀[∃ i, aᵢ ∈ A'ᵢ] ≤ ∑_β (1/T)(1/η_{βT} + ∑_t η_{βt})(2|N_β| G_β + 2 L_β (∑_{i ∈ N_β} Gᵢ)²)`. 

The Lipschitz moduli are non-negative (`0 ≤ L_β`), as a Lipschitz modulus is in the source. This
hypothesis is what distinguishes this statement from the superseded `GradDynFPA.proposition_3_1`. -/
theorem proposition_3_1_v2 {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ i, A i) → ℝ)
    {I : Type*} [Fintype I] [DecidableEq I] (blk : ι → Option I)
    (hb : (β : I) → Profile (fun i : {i // blk i = some β} => A i.1) → ℝ)
    (Gh Lh : I → ℝ) (G : ι → ℝ) (A' : ∀ i, Finset (A i))
    (htan : ∀ β, IsTangentialP (hb β))
    (hlip : ∀ β, IsLipDiffP (hb β) (Lh β))
    (hLh : ∀ β, 0 ≤ Lh β)
    (hGh : ∀ β, ∀ y ∈ mixedProfiles (fun i : {i // blk i = some β} => A i.1),
      pl2 (pgrad (hb β) y) ≤ Gh β)
    (hG : ∀ i, ∀ x ∈ mixedProfiles A, l2 (utilGrad u i x) ≤ G i)
    (hLyap : LyapunovCond u (fun z => ∑ β, hb β (fun i => z i.1)) A')
    (T : ℕ) (hT : 1 ≤ T) (η : I → ℕ → ℝ) (x : ℕ → Profile A)
    (hrun : IsOGARun u blk η T x) :
    ∑ a : (∀ j, A j), timeAvg x T a * (if ∃ i, a i ∈ A' i then 1 else 0) ≤
      ∑ β, (1 / (T : ℝ)) * (1 / η β T + ∑ t ∈ Icc 1 T, η β t) *
        (2 * ((univ.filter (fun i => blk i = some β)).card : ℝ) * Gh β +
          2 * Lh β * (∑ i ∈ univ.filter (fun i => blk i = some β), G i) ^ 2) := by sorry

end GradDynFPA
