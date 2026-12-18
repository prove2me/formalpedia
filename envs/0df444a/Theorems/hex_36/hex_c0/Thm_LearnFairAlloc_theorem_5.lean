-- Prove2me | Theorems.hex_36.hex_c0.Thm_LearnFairAlloc_theorem_5
-- name    : LearnFairAlloc.theorem_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:55:01.627526+00:00
-- url     : https://prove2.me/theorems/36c07a43-f8a0-5ebd-8143-10ced21435ba
-- title:
--   Theorem 5 — membership-model algorithms with fewer than T = (4/3)^{min(m−n,n)}/(⌊m/n⌋+1) proposals fail with positive probability
-- statement:
--   Let $1\le n<m$, with $n$ agents having identical binary additive valuations on $m$ goods. Let $\Gamma$ make the item values i.i.d. Bernoulli$(1/2)$, and let $T=\frac{1}{\lfloor m/n\rfloor+1}\left(\frac43\right)^{\min(m-n,n)}$.
--
--   (i) Let $(\Omega,\mu)$ be any probability space, and let $(\mathrm{alg}_\omega)_{\omega\in\Omega}$ be adaptive membership-model algorithms such that each event $\{\omega : \mathrm{alg}_\omega$ proposes $a$ after history $h\}$ is measurable. If every $\mathrm{alg}_\omega$ makes fewer than $T$ proposals under every valuation, then $\Pr_{v\sim\Gamma,\,\omega\sim\mu}[\mathrm{alg}_\omega$ finds an EF1 allocation under $v]<1$.
--
--   (ii) Consequently, if the randomized algorithm succeeds with probability $1$ on every valuation, then some valuation and some random outcome make it propose at least $T$ allocations.
--
--   Differences from the source:
--   - encoding: a (possibly randomized) algorithm → a family of deterministic adaptive membership algorithms indexed by an arbitrary probability space $(\Omega,\mu)$ independent of $v$, with each event $\{\omega : \mathrm{alg}_\omega(h)=a\}$ measurable; reason: this is a randomized adaptive algorithm with its random seed made explicit, and measurability is what makes $\Pr_{v,\mathrm{ALG}}$ defined.
--   - encoding: "makes fewer than $T$ allocation proposals" → under every valuation and every seed the algorithm has stopped before proposal number $t$ for some natural $t<T$; reason: interaction complexity is the number of proposals (p. 8).
--   - encoding: $\Gamma$ and $n$ agents → the uniform distribution on `Fin m → Bool` and $0<n$; reason: the uniform law on $\{0,1\}^m$ is the i.i.d. Bernoulli$(1/2)$ law, and the agent set is nonempty.
--   - reading: "to guarantee EF1 on all valuations, any algorithm must make at least $T$ allocation proposals in the worst case" → a randomized algorithm that succeeds almost surely on every valuation has some valuation and random outcome on which it makes at least $T$ proposals; reason: the proof states that a fixed valuation has positive failure probability when every outcome uses fewer than $T$ proposals, while worst-case randomized complexity ranges over the random outcome as well as the valuation.
-- source:
--   Liu, Kempe and Micha, arXiv:2606.31457v3, Theorem 5, p. 23 (PDF 24); proof pp. 23–24 (PDF 24–25)

import Mathlib
import Definitions.hex_ae.hex_14.Def_LearnFairAlloc_Membership

open MeasureTheory

namespace LearnFairAlloc

/-- Theorem 5 (arXiv:2606.31457v3, p. 23, PDF 24): `n ≥ 1` agents, `m > n` goods, identical binary
additive valuations, Γ the i.i.d. Bernoulli(1/2) distribution of the item values and
`T = (1/(⌊m/n⌋ + 1)) · (4/3)^{min(m−n, n)}`.
(i) Every (possibly randomized, adaptive) membership-model algorithm that makes fewer than `T`
    proposals finds an EF1 allocation with probability `< 1`, jointly over `v ∼ Γ` and its own
    randomness (an arbitrary probability space `(Ω, μ)` independent of `v`).
(ii) Every randomized algorithm that succeeds almost surely on every valuation has some valuation
    and random outcome on which it makes at least `T` proposals. -/
theorem theorem_5 (n m : ℕ) (hn : 0 < n) (hnm : n < m) :
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (alg : Ω → MembershipAlg n m),
        (∀ (h : List Bool) (a : Option (Allocation n m)), MeasurableSet {ω | alg ω h = a}) →
        (∀ ω b, MakesFewerThan (alg ω) b (thresholdT n m)) →
        ((gammaMeasure m).prod μ) {p | Succeeds (alg p.2) p.1} < 1) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (alg : Ω → MembershipAlg n m),
        (∀ (h : List Bool) (a : Option (Allocation n m)), MeasurableSet {ω | alg ω h = a}) →
        (∀ b : Fin m → Bool, μ {ω | Succeeds (alg ω) b} = 1) →
        ∃ ω b, ∀ t : ℕ, (t : ℝ) < thresholdT n m → proposal (alg ω) b t ≠ none) := by sorry

end LearnFairAlloc
