-- Prove2me | Theorems.hex_3f.hex_2e.Thm_RandRegSparse_theorem_3_4
-- name    : RandRegSparse.theorem_3_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:37:01.890625+00:00
-- url     : https://prove2.me/theorems/3f2e5dfe-b69b-5f1c-8308-18d908c3b6d5
-- title:
--   Theorem 3.4 — random regular bipartite graphs are optimally sparse for process flexibility over $\mathcal B(p)$
-- statement:
--   Fix $p\in(0,1)$ and let $q=1-p$.
--
--   **(a) $\epsilon$-fractional loss.** There are constants $\epsilon_0,c_1>0$ such that for every $0<\epsilon<\epsilon_0$ there is $N$ with the following property: for all $n\ge N$, every integer $d\ge\frac{\log(1/\epsilon)+c_1\log\log(1/\epsilon)}{\log(1/q)}$ and every $\mathcal D\in\mathcal B(p)$, a random $G\sim G(n,n,d)$ satisfies $P_G\{L_{\mathcal D}(G)\le\epsilon n\}\ge1-1/n$.
--
--   **(b) Constant loss.** For every $\delta>0$ and every $\ell\ge64/\delta+2/p$ there is $N$ with the following property: for all $n\ge N$, every integer $d\ge\frac{(1+\delta)\log n}{\log(1/q)}$ and every $\mathcal D\in\mathcal B(p)$, $P_G\{L_{\mathcal D}(G)\le\ell\}\ge1-1/n$.
--
--   Here $L_{\mathcal D}(G)=\mathbb E_{D\sim\mathcal D}[L(G,D)]$ is computed for the fixed graph $G$, and the guarantee holds for each $\mathcal D$ separately.
--
--   Differences from the source:
--   - encoding: G ∼ G(n,n,d), a multigraph → uniform bijection σ of half-edges Fin n × Fin d; the loss is taken on its support σ.Adj; reason: the LP (2.1) depends only on which pairs are joined (p. 10); same law
--   - encoding: L_D(G) = E_{D∼D}[L(G,D)] → Bochner integral ∫ flexLoss σ.Adj D dμ; reason: for μ ∈ B(p) the integrand is bounded and continuous, so the integral is the expectation
--   - reading: for all sufficiently large n → ∃ N, ∀ n ≥ N, with N chosen after ε (resp. δ, ℓ) and before d and the distribution; reason: the proof (p. 15) needs n large only through c_n(ε′)/ε′ ≤ 1/n, which does not involve d or D
-- source:
--   Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network Designs, arXiv:2606.14995v2, Theorem 3.4, p. 10

import Mathlib
import Definitions.hex_70.hex_0b.Def_RandRegSparse_Flexibility
import Definitions.hex_a7.hex_e4.Def_RandRegSparse_BipartiteConfig

namespace RandRegSparse

open MeasureTheory

/-- **Theorem 3.4** (Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network
Designs, arXiv:2606.14995v2, Theorem 3.4, p. 10). Fix `p ∈ (0, 1)` and `q = 1 − p`.
(a) There are `ε₀, c₁ > 0` such that for every `0 < ε < ε₀`, all sufficiently large `n` and every
integer `d ≥ (log(1/ε) + c₁ log log(1/ε))/log(1/q)`, a random `G ∼ G(n, n, d)` satisfies
`P_G{L_D(G) ≤ εn} ≥ 1 − 1/n` for every `D ∈ B(p)`.
(b) For every `δ > 0` and `ℓ ≥ 64/δ + 2/p`, all sufficiently large `n` and every integer
`d ≥ (1 + δ) log n / log(1/q)`, `P_G{L_D(G) ≤ ℓ} ≥ 1 − 1/n` for every `D ∈ B(p)`.

**Formalization Note.** `G(n, n, d)` is the uniform law on half-edge bijections `BiConfig n d`
(`bcmProb`); the loss of the multigraph is the loss of its support `σ.Adj`. `L_D(G)` is
`expectedFlexLoss σ.Adj μ = ∫ L(G, D) dμ(D)` for the fixed graph. "All sufficiently large `n`" is
`∃ N, ∀ n ≥ N`, with `N` chosen after `ε` (resp. `δ, ℓ`) and before `d` and the distribution; the
`∀ μ ∈ B(p)` is outside `P_G`. `log` is the natural logarithm. -/
theorem theorem_3_4 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d : ℕ,
        (Real.log (1 / ε) + c₁ * Real.log (Real.log (1 / ε))) / Real.log (1 / (1 - p)) ≤ (d : ℝ) →
        ∀ μ : Measure (Fin n → ℝ), IsBoundedDemand p μ →
          1 - 1 / (n : ℝ) ≤
            bcmProb (fun σ : BiConfig n d => expectedFlexLoss σ.Adj μ ≤ ε * n)) ∧
    (∀ δ : ℝ, 0 < δ → ∀ ℓ : ℝ, 64 / δ + 2 / p ≤ ℓ →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d : ℕ,
        (1 + δ) * Real.log n / Real.log (1 / (1 - p)) ≤ (d : ℝ) →
        ∀ μ : Measure (Fin n → ℝ), IsBoundedDemand p μ →
          1 - 1 / (n : ℝ) ≤
            bcmProb (fun σ : BiConfig n d => expectedFlexLoss σ.Adj μ ≤ ℓ)) := by sorry

end RandRegSparse
