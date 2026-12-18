-- Prove2me | Theorems.hex_34.hex_35.Thm_GradDynFPA_lemma_A_1
-- name    : GradDynFPA.lemma_A_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:51:20.560973+00:00
-- url     : https://prove2.me/theorems/343581f2-d94a-530e-a22a-d75236717320
-- title:
--   Lemma A.1 (corrected: part (1) bounds the utility gradient's component in the simplex direction) — effective bounds G_i and L_i for the mixed extension
-- statement:
--   In the mixed extension of a finite normal-form game, let $i$ be a player, $D_i = |A_i|$ and $D = \sum_j D_j$.
--
--   1. For every $M \ge \max_{a_{-i}, a_i, a'_i}\{u_i(a) - u_i(a'_i, a_{-i})\}$ and every $x \in X$, the component of $\nabla_i u_i(x)$ in the direction space of the affine span of $\Delta(A_i)$ satisfies
--   $$\Big\|\nabla_i u_i(x) - \tfrac{1}{D_i}\mathbf 1\mathbf 1^T\nabla_i u_i(x)\Big\| \le D_i\, M.$$
--   2. For every $M \ge \max_a |u_i(a)|$ and all $x, y \in X$, $\|\nabla_i u_i(x) - \nabla_i u_i(y)\| \le D\, M\, \|x - y\|$.
--
--   Differences from the source:
--   - correction: (1) Gᵢ = Dᵢ·max(uᵢ(a) − uᵢ(a'ᵢ, a₋ᵢ)) as a bound on ‖∇ᵢuᵢ‖ (Definition 8(a), footnote 3) → the bound for the projected gradient ∇ᵢuᵢ(x) − (1/Dᵢ)𝟏𝟏ᵀ∇ᵢuᵢ(x); reason: false for the ambient gradient: constant utilities uᵢ ≡ 1 give maximum 0 but ‖∇ᵢuᵢ(x)‖ = √Dᵢ; the proof (p. 29) bounds exactly the projected vector ("working in the affine span of each Δ(Aᵢ), it is sufficient to consider …"), which is what online gradient ascent and tangential potentials see
--   - encoding: "we may set Gᵢ = Dᵢ · max …, Lᵢ = D · max |uᵢ(a)|" → for every M at least the maximum, the bounds with Dᵢ·M and D·M; reason: equivalent: the bounds are monotone in M (Dᵢ, D ≥ 0) and M = the maximum is allowed; avoids a maximum over a possibly empty set
-- source:
--   Mete Şeref Ahunbay, Weiqiang Zheng and Tao Lin, Gradient Dynamics in First-Price Auctions: Iterative Strategy Elimination via Cubic Potentials, arXiv:2606.05108v1, Lemma A.1, p. 29 (PDF 29); Definition 8, p. 29

import Mathlib
import Definitions.hex_d8.hex_c2.Def_GradDynFPA_mixedUtil

/-!
# Lemma A.1 — effective gradient bound and Lipschitz modulus of the utility gradient

Ahunbay, Zheng and Lin, arXiv:2606.05108v1, Lemma A.1, p. 29 (PDF 29).
-/

namespace GradDynFPA

open Finset

/-- **Lemma A.1** (arXiv:2606.05108v1, p. 29), corrected in part (1). In the mixed extension of a
finite normal-form game, for each player `i`, with `Dᵢ = |Aᵢ|` and `D = ∑ⱼ Dⱼ`:
1. for every `M ≥ max_{a₋ᵢ, aᵢ, a'ᵢ} (uᵢ(a) − uᵢ(a'ᵢ, a₋ᵢ))` and every `x ∈ X`, the component of
   `∇ᵢuᵢ(x)` in the direction space of the affine span of `Δ(Aᵢ)`,
   `∇ᵢuᵢ(x) − (1/Dᵢ) 𝟏 𝟏ᵀ∇ᵢuᵢ(x)`, has Euclidean norm at most `Dᵢ · M`;
2. for every `M ≥ max_a |uᵢ(a)|` and all `x, y ∈ X`,
   `‖∇ᵢuᵢ(x) − ∇ᵢuᵢ(y)‖ ≤ D · M · ‖x − y‖`. -/
theorem lemma_A_1 {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ i, A i) → ℝ) (i : ι) :
    (∀ M : ℝ, (∀ (a : ∀ j, A j) (a' : A i), u i a - u i (Function.update a i a') ≤ M) →
      ∀ x ∈ mixedProfiles A,
        l2 (fun ai => utilGrad u i x ai -
            (1 / (Fintype.card (A i) : ℝ)) * ∑ b, utilGrad u i x b) ≤
          (Fintype.card (A i) : ℝ) * M) ∧
    (∀ M : ℝ, (∀ a : ∀ j, A j, |u i a| ≤ M) →
      ∀ x ∈ mixedProfiles A, ∀ y ∈ mixedProfiles A,
        l2 (utilGrad u i x - utilGrad u i y) ≤
          (∑ j, (Fintype.card (A j) : ℝ)) * M * pl2 (x - y)) := by sorry

end GradDynFPA
