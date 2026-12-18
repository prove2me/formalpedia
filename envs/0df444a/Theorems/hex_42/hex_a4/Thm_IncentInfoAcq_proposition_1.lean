-- Prove2me | Theorems.hex_42.hex_a4.Thm_IncentInfoAcq_proposition_1
-- name    : IncentInfoAcq.proposition_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:39.68498+00:00
-- url     : https://prove2.me/theorems/42a4aee2-9176-5435-bdd1-76cc41091137
-- title:
--   Proposition 1 — $n$-dimensional state: cutoffs optimal for every cost iff increasing elasticity above $n$; $d^*$ with $\eta^{-1}(n)$ is optimal (corrected: some $\lambda(t)>0$ for $d^*$)
-- statement:
--   Suppose the state is $n$-dimensional ($n \ge 1$). The following are equivalent: (1) for every cost function there exists an optimal transfer that is a cutoff transfer; (2) the same for every increasing, convex, continuously differentiable cost function; (3) $\varphi$ satisfies increasing elasticity above $n$. Moreover, if $\varphi$ satisfies increasing elasticity above $n$, the cutoff transfer $d^* = \min\{d \ge \bar d \mid \lambda(d)d \ge \eta^{-1}(n)\}$ exists and is optimal (when some transfer induces positive precision).
--
--   Differences from the source:
--   - reading: n-dimensional state with a symmetric, single-peaked density depending on the Euclidean distance → density λⁿ ϕ(λ‖x − θ‖) on ℝⁿ with ϕ an even C¹ profile, antitone on [0, ∞), ∫_{ℝⁿ} ϕ(‖x‖) dx = 1; reason: λⁿ is the density scaling of θ + ε/λ in ℝⁿ (the proof's E(λ; d) = ∫_0^{λd} ϕ(r) d(V_n rⁿ), p. 56); for n = 1 it is the baseline
--   - correction: the cutoff transfer d* = min{d ≥ d̄ | λ(d)d ≥ η⁻¹(n)} is optimal (no restriction on the cost) → adds the hypothesis that some admissible transfer induces a positive precision; then d̄ and d* exist and d* is optimal; reason: the proof sets this case aside ('If there is no t such that λ(t) > 0, then the problem is trivial', p. 45, footnote 26); there the set defining d* can be empty: c(0) = 0 and c = 10 on (0, ∞) (lower semicontinuous, well posed) give λ(d) = 0 for every d, so λ(d)d = 0 < η⁻¹(1)
--   - encoding: d* = min{d ≥ d̄ | λ(d)d ≥ η⁻¹(n)}, d̄ = min{d ≥ 0 | π(d) ≥ 0} → both minima stated as IsLeast; reason: the paper asserts both are attained
--   - reading: 'every cost function', with λ(t) = max[argmax E(·; t) − c(·)] presupposed to exist (footnote 18, p. 12; p. 15) → costs with WellPosed ϕ c: for every admissible t, argmax_{λ ≥ 0} E(λ; t) − c(λ) has a largest element; reason: the paper's presupposition; read literally the result fails for c ≡ 0 and Gaussian ϕ (E(·; d) = 2Φ(λd) − 1 increases strictly to 1, so no transfer has an optimal precision and no transfer is optimal); it covers footnote 18's sufficient conditions and every test cost of the necessity proof (increasing, convex, C¹, tending to +∞)
--   - encoding: lower semicontinuous cost c(λ) of the precision λ ∈ [0, ∞) (p. 8) → c : ℝ → ℝ with LowerSemicontinuousOn c [0, ∞); reason: precisions are nonnegative; the values of c at negative arguments are never used
--   - reading: increasing, convex, and continuously differentiable cost function → MonotoneOn, ConvexOn and ContDiffOn ℝ 1 on [0, ∞) (one-sided derivative at 0); reason: the paper uses 'increasing' for weakly increasing (footnote 7, Appendix A) and costs are defined on [0, ∞)
--   - encoding: transfers valued through a utility u, strictly increasing with u(0) = 0, u(1) = 1 (p. 9) → transfers paid in utils (u = id); reason: p. 10: equivalent and without loss of generality; the statement for a general u is this one after t ↦ u ∘ t
--   - encoding: η(x) = −xϕ′(x)/ϕ(x) for x > 0, η(x) = +∞ where ϕ(x) = 0 (Definition 1) → eta ϕ : ℝ → EReal, ⊤ where ϕ = 0, so η(0) = 0; reason: extended-real values as in Definition 1; η(0) = 0 is Appendix D's convention (p. 58) and the formula's value since ϕ(0) > 0
-- source:
--   F. Wu, Incentivizing Information Acquisition, arXiv:2410.13978v5, Proposition 1, §5.1, p. 23; proof p. 56

import Mathlib
import Definitions.hex_37.hex_3b.Def_IncentInfoAcq_MultiDim
import Definitions.hex_58.hex_7d.Def_IncentInfoAcq_Elasticity

namespace IncentInfoAcq

/-- **Proposition 1** (arXiv:2410.13978v5, §5.1, p. 23; proof p. 56). Suppose the state is
`n`-dimensional. The following are equivalent: (1) for every cost function there exists an optimal
transfer that is a cutoff transfer; (2) the same for every increasing, convex and continuously
differentiable cost function; (3) `ϕ` satisfies increasing elasticity above `n`. Moreover, if `ϕ`
satisfies increasing elasticity above `n`, the cutoff transfer `d* = min{d ≥ d̄ | λ(d) d ≥ η⁻¹(n)}`
is optimal (and `η⁻¹(n)` is finite: `η > n` somewhere).

**Formalization Note** Same readings as Theorems 1 and 2: costs lower semicontinuous on `[0, ∞)`
with a well-posed agent problem; the `d*` part assumes some admissible transfer induces a positive
precision. -/
theorem proposition_1 (n : ℕ) (hn : 1 ≤ n) (ϕ : ℝ → ℝ) (hϕ : IsRadialDensity n ϕ) :
    List.TFAE
      [∀ c : ℝ → ℝ, LowerSemicontinuousOn c (Set.Ici 0) → WellPosedN n ϕ c →
          ∃ d, 0 ≤ d ∧ IsOptimalN n ϕ c (cutoffN n d),
        ∀ c : ℝ → ℝ, MonotoneOn c (Set.Ici 0) → ConvexOn ℝ (Set.Ici 0) c →
          ContDiffOn ℝ 1 c (Set.Ici 0) → WellPosedN n ϕ c → ∃ d, 0 ≤ d ∧ IsOptimalN n ϕ c (cutoffN n d),
        IncreasingElasticityAbove ϕ (n : ℝ)] ∧
    (IncreasingElasticityAbove ϕ (n : ℝ) → ∀ c : ℝ → ℝ, LowerSemicontinuousOn c (Set.Ici 0) →
      WellPosedN n ϕ c → (∃ t, IsAdmissibleN n t ∧ 0 < inducedPrecisionN n ϕ c t) →
      (∃ x, 0 < x ∧ (((n : ℝ)) : EReal) < eta ϕ x) ∧
      ∃ dbar, IsLeast {d | 0 ≤ d ∧ ParticipatesN n ϕ c (cutoffN n d)} dbar ∧
        ∃ dstar, IsLeast {d | dbar ≤ d ∧ etaInv ϕ (n : ℝ) ≤ inducedPrecisionN n ϕ c (cutoffN n d) * d}
            dstar ∧ IsOptimalN n ϕ c (cutoffN n dstar)) := by sorry

end IncentInfoAcq
