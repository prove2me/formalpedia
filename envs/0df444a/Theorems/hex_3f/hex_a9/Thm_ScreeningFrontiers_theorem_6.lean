-- Prove2me | Theorems.hex_3f.hex_a9.Thm_ScreeningFrontiers_theorem_6
-- name    : ScreeningFrontiers.theorem_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:55.16749+00:00
-- url     : https://prove2.me/theorems/3fa900ec-8e0d-534c-8466-d66d490ffa44
-- title:
--   Theorem 6 — local robustness of frontiers to multidimensional types
-- statement:
--   Finite $X\ni\emptyset$, demand curves $P(x,\cdot)$ strictly decreasing and $C^1$ on $[0,1]$ ($P(\emptyset,\cdot)=0$), welfare weight $\lambda$ continuous, nonincreasing, nonnegative on $K=\prod_x[P(x,1),P(x,0)]$. If $X^\star$ is a surplus-elasticity frontier (resp. generalized frontier) of the model $v(x,t)=P(x,1-t)$, then for every $\varepsilon>0$ there is $\delta>0$ such that for every $\gamma$ with demand curves $P$, $\delta$-close to $\gamma_{mon}$ and $E_\gamma[\lambda]\le1$: $V(X^\star\cup\{\emptyset\},\gamma)\ge V(X,\gamma)-\varepsilon$. If $X^\star$ is a strong frontier, $V(X^\star\cup\{\emptyset\},\gamma)\ge V(\Delta(X),\gamma)-\varepsilon$.
--
--   Differences from the source:
--   - reading: for any within-δ-positively-correlated γ (objective class with E[λ(v)] ≤ 1) → the hypothesis E_γ[λ] ≤ 1 on each γ; reason: the objective class requires it (p. 72); footnote 38's vacuous case is kept
--   - reading: type space: a compact product set K containing the supports → K = ∏_x [P(x,1), P(x,0)]; reason: p. 73
--   - encoding: γ's sold-alone demand curves coincide with {P(x,·)} → each x-marginal of γ is the law of P(x,U), U ∼ U[0,1]; reason: P(x,q) is the (1 − q)-quantile of the x-marginal
--   - encoding: frontiers "given {P(x,·)}" → frontiers of the one-dimensional model v(x,t) = P(x,1−t), v_t = −∂_qP, t ∈ [0,1] uniform; reason: the construction of the proof, p. 73
--   - reading: "the same holds among all stochastic mechanisms" → deterministic X⋆ mechanisms within ε of V(∆(X),γ); reason: proof, p. 75
--   - encoding: V(Y,γ) real → EReal suprema; reason: V is finite
--   - encoding: λ(v) continuous and nonincreasing on the compact type space → λ continuous and coordinatewise nonincreasing on all of ℝ^X, nonnegative on K; reason: only values on K enter (every γ considered is concentrated on K), and λ ∘ (coordinatewise clamp to K) extends any such λ on K continuously and monotonically
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Theorem 6, p. 73

import Mathlib
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_01.hex_81.Def_ScreeningFrontiers_GeneralizedFrontier
import Definitions.hex_45.hex_0a.Def_ScreeningFrontiers_Multidimensional

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **Theorem 6** (arXiv:2602.20087v2, Theorem 6, p. 73). Consider any collection of sold-alone
demand curves `{P(x,·)}_{x ∈ X}` where each `P(x,·)` is strictly decreasing and continuously
differentiable (for `x ≠ ∅`). Suppose that `X⋆` is a surplus-elasticity frontier given
`{P(x,·)}`. Then for any `ε > 0` there exists `δ > 0` such that, for any
within-`δ`-positively-correlated distribution `γ` whose sold-alone demand curves coincide with
`{P(x,·)}`, the menu `X⋆` yields an objective value within `ε` of the optimal objective value.
Moreover, the same holds if `X⋆` is a generalized frontier, and the same holds among all
stochastic mechanisms if `X⋆` is a strong frontier.

Setting (Appendix B, p. 72): finite `X` containing `∅ = o` with `P(o,·) = 0`; types are value
vectors in `K = ∏_x [P(x,1), P(x,0)]`; the welfare weight `λ(v)` is continuous, nonnegative and
nonincreasing, fixed before `ε` (so `δ` depends on `ε`, the demand curves and `λ`, not on `γ`);
each `γ` considered satisfies `E_γ[λ] ≤ 1`. The frontiers are those of the one-dimensional model
`v(x,t) = P(x,1−t)`, `t ∈ [0,1]` (p. 73). -/
theorem theorem_6 {X : Type*} [Fintype X] [TopologicalSpace X] [DiscreteTopology X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (o : X) (P : X → ℝ → ℝ) (hPo : ∀ q, P o q = 0)
    (hPdec : ∀ x, x ≠ o → StrictAntiOn (P x) (Icc 0 1))
    (hPC1 : ∀ x, x ≠ o → ContDiffOn ℝ 1 (P x) (Icc 0 1))
    (lam : (X → ℝ) → ℝ) (hlam_cont : Continuous lam) (hlam_anti : Antitone lam)
    (hlam_nn : ∀ w ∈ typeBox P, 0 ≤ lam w) (Xs : Set X) :
    (IsSEFrontier (valueFromDemand P) (derivFromDemand P) o 0 1 Xs →
      ∀ ε > 0, ∃ δ > 0, ∀ γ : Measure (X → ℝ), IsProbabilityMeasure γ → HasDemandCurves γ P →
        IsDeltaClose δ (typeBox P) γ (comonotoneLaw P) → ∫ w, lam w ∂γ ≤ 1 →
          mdValue detUtil (typeBox P) γ lam univ - (ε : EReal) ≤
            mdValue detUtil (typeBox P) γ lam (insert o Xs)) ∧
    (IsGeneralizedFrontier (valueFromDemand P) 0 1 Xs →
      ∀ ε > 0, ∃ δ > 0, ∀ γ : Measure (X → ℝ), IsProbabilityMeasure γ → HasDemandCurves γ P →
        IsDeltaClose δ (typeBox P) γ (comonotoneLaw P) → ∫ w, lam w ∂γ ≤ 1 →
          mdValue detUtil (typeBox P) γ lam univ - (ε : EReal) ≤
            mdValue detUtil (typeBox P) γ lam (insert o Xs)) ∧
    (IsStrongFrontier (valueFromDemand P) (derivFromDemand P) o 0 1 Xs →
      ∀ ε > 0, ∃ δ > 0, ∀ γ : Measure (X → ℝ), IsProbabilityMeasure γ → HasDemandCurves γ P →
        IsDeltaClose δ (typeBox P) γ (comonotoneLaw P) → ∫ w, lam w ∂γ ≤ 1 →
          mdValue lotUtil (typeBox P) γ lam {a | IsProbabilityMeasure a} - (ε : EReal) ≤
            mdValue detUtil (typeBox P) γ lam (insert o Xs)) := by sorry

end ScreeningFrontiers
