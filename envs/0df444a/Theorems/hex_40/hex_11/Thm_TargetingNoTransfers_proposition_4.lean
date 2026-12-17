-- Prove2me | Theorems.hex_40.hex_11.Thm_TargetingNoTransfers_proposition_4
-- name    : TargetingNoTransfers.proposition_4
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T22:00:36.774568+00:00
-- url     : https://prove2.me/theorems/4011656e-ab35-5461-9841-abf11feb758d
-- title:
--   Proposition 4 — a Pareto-efficient (subject to S') IC rule is the pure option mechanism a.e.
-- statement:
--   Under the standing assumptions, let $x$ be Pareto-efficient subject to the supply constraint (S') — $x$ satisfies (S') and no allocation rule $\tilde x$ satisfying (S') has $\theta\cdot\tilde x(\theta)\ge\theta\cdot x(\theta)$ for all $\theta$ with strict inequality on a set of positive mass — and let $x$ satisfy (IC'). Then, with $q$ the market-clearing vector of pure options, $x(\theta)=q_ie_i$ for $G$-almost every $\theta\in\Gamma_i$, for every $i$.
--
--   Differences from the source:
--   - generalization: primitives derived from a value distribution F (λ(Θ) = E[Σ_j V_j | Θ], G the law of Θ = V/Σ_j V_j) → abstract primitives P = (λ, g, s) with P.Standing: λ measurable, 0 ≤ λ ≤ C on Γ, λ > 0 G-a.e.; g a density of G on Γ satisfying Assumption 1; reason: the captain brief allows abstract primitives; every F-derived triple has these properties (λ bounded because V is, positive because F({0}) = 0), so the source statement is the special case
--   - reading: supplies s > 0 → every coordinate s_i > 0 (s ≫ 0); reason: Definition 1 needs q ∈ R^N_{++} with all supplies binding; Proposition 3 and Lemma 12 state s ≫ 0 and footnote 7 treats zero coordinates separately
--   - encoding: g ∈ H¹(Γ) (Assumption 1) with boundary and interface integrals taken with the Sobolev trace of g (p. 44) → the weak gradient (P.grad, weak-derivative identity against smooth test functions compactly supported in Γ°) and the trace (P.tr, Green's identity of Theorem 5 on Γ and on every pure-option region Γ_i(q)) are carried as data; reason: Mathlib has no Sobolev spaces or traces; for g ∈ H¹ these objects exist and are unique a.e. (the quasi-continuous representative is the trace on every such face), so no instance is excluded
--   - encoding: points and allocations in R^N, goods 1,…,N, m and σ the (N−1)- and (N−2)-dimensional Lebesgue/Hausdorff measures → EuclideanSpace ℝ (Fin N), goods Fin N, m and σ the normalized Hausdorff measures (ω_d/2^d)·μH[d]; reason: Hausdorff measure needs the Euclidean metric; the normalization makes μH[d] the d-dimensional surface measure
--   - encoding: allocation rules x : Γ → R^N_+ (measurability implicit in the integrals of (S'), (O')) → components of x are G-integrable (which carries a.e.-strong measurability); integrals of (S') are componentwise Bochner integrals; reason: a non-integrable rule cannot satisfy (S') in the paper's sense; this rules out the Bochner junk value 0
--   - reading: x Pareto-efficient subject to the supply constraint (S') → x is an allocation rule satisfying (S') and no allocation rule satisfying (S') weakly improves every type and strictly a positive G-mass; reason: the proof (p. 55) starts from 'every supply constraint must bind', which presupposes that x satisfies (S')
-- source:
--   Tokarski, Targeting Without Transfers, arXiv:2602.00487v7, Proposition 4, p. 20

import Mathlib
import Definitions.hex_0e.hex_82.Def_TargetingNoTransfers_Conditions

open MeasureTheory

namespace TargetingNoTransfers

/-- **Proposition 4** (Tokarski, *Targeting Without Transfers*, arXiv:2602.00487v7, Proposition 4, pp. 20–21). If `x` is Pareto-efficient subject to the
supply constraint (S') and satisfies (IC'), it coincides a.e. with the pure option mechanism:
with `q` the unique market-clearing vector of pure options, `x(θ) = q_i e_i` for a.e. `θ ∈ Γ_i`.

**Formalization Note.** Pareto efficiency subject to (S') includes that `x` itself satisfies
(S') (the proof's first step makes every supply constraint bind). "a.e." is `G`-a.e.
-/
theorem proposition_4 {N : ℕ} (P : Primitives N) (hP : P.Standing) (x : Pt N → Pt N)
    (hpar : IsParetoSubjectToS P.G P.s x) (hIC : IsIC x) :
    ∀ (q : Pt N) (x₀ : Pt N → Pt N), IsPureOptionMech P.G P.s q x₀ →
      ∀ i, ∀ᵐ θ ∂P.G, θ ∈ region q i → x θ = q i • basisVec i := by sorry

end TargetingNoTransfers
