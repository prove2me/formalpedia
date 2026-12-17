-- Prove2me | Theorems.hex_30.hex_53.Thm_ContractMechDesigner_lemma_C_7
-- name    : ContractMechDesigner.lemma_C_7
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:17:24.562079+00:00
-- url     : https://prove2.me/theorems/3053fabc-0300-5baa-a233-1a204637bf52
-- title:
--   Lemma C.7 — $\phi^{(n)}$ decreases and $\theta^{(n)}$ increases in $n$
-- statement:
--   Let $\phi^{(n)}$ and $\theta^{(n)}$ be the virtual value function and the monopoly reserve of $F^n$, the law of the maximum of $n\ge1$ i.i.d. draws from $F$. If $F^n$ is regular, then $\phi^{(n)}(z)\ge\phi^{(n+1)}(z)$ for every $z\in\mathrm{supp}(F)$ and $\theta^{(n+1)}\ge\theta^{(n)}$.
--
--   Differences from the source:
--   - encoding: every $z\in\mathrm{supp}(F)$ → every $z\in\mathrm{supp}(F)$ at which $\phi^{(n+1)}(z)$ is a real number; reason: elsewhere $\phi^{(n+1)}(z)=-\infty$ and the inequality is trivial
--   - reading: 'for any i.i.d. random variables' → $F$ satisfies the standing Assumption 2.3; $n\ge1$; reason: $\phi^{(n)}$ and $\theta^{(n)}$ are defined under it; the lemma is applied to contribution distributions
--   - encoding: $\theta^{(n+1)}\ge\theta^{(n)}$ → for every $\theta_n$, $\theta_{n+1}$ that are the largest revenue-maximizing prices of $F^n$, $F^{n+1}$, $\theta_n\le\theta_{n+1}$; reason: the page presupposes that both reserves exist; on an unbounded support the maximum need not be attained ($1-F(z)=1/(z-\frac12)$ on $[\frac32,\infty)$, $n=1$), where the `sSup` in `monopolyReserve` would be the junk value $0$; for contribution laws (support bounded by $r$) both exist and the statements coincide
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, Lemma C.7, p. 37 (PDF 38)

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem

open MeasureTheory ProbabilityTheory Set

namespace ContractMechDesigner

/-- Bai, Feng, Liu, Ma and Xiao, *Contracting with a Mechanism Designer*, arXiv:2507.12054v2,
Lemma C.7, p. 37 (PDF 38): let `ϕ^{(n)}`, `θ^{(n)}` be the virtual value function and the
monopoly reserve of `F^n` (the law of the maximum of `n` i.i.d. draws from `F`). If `F^n` is regular,
then `ϕ^{(n)}(z) ≥ ϕ^{(n+1)}(z)` for every `z ∈ supp(F)` and `θ^{(n+1)} ≥ θ^{(n)}`.

**Formalization Note.** `F` satisfies the standing Assumption 2.3 (the lemma is applied to
contribution distributions). The pointwise inequality is stated where `ϕ^{(n+1)}(z)` is a real
number (`vvDomain`); at the remaining support point (the bottom of the support, where the density of
`F^{n+1}` vanishes) the paper's `ϕ^{(n+1)}` is `−∞` and the inequality is trivial. `n ≥ 1`.
The monopoly reserve `θ^{(k)}` is the largest revenue-maximizing price of `F^k` (footnote 12); the
monotonicity is stated for the largest maximizers `θ^{(n)}`, `θ^{(n+1)}` whenever they exist, as the
page presupposes. (On a law with unbounded support the maximum of the posted revenue of `F^{n+1}`
need not be attained, e.g. `1 − F(z) = 1/(z − 1/2)` on `[3/2, ∞)` with `n = 1`; there the `sSup`
in `monopolyReserve` would be the junk value `0`.) -/
theorem lemma_C_7 (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Assumption23 μ) (n : ℕ)
    (hn : 1 ≤ n) (hreg : IsRegular (maxLaw μ n)) :
    (∀ z ∈ μ.support, z ∈ vvDomain (maxLaw μ (n + 1)) →
      virtualValue (maxLaw μ (n + 1)) z ≤ virtualValue (maxLaw μ n) z) ∧
      ∀ θn θn1 : ℝ, IsGreatest {θ | IsRevenueMaximizer (maxLaw μ n) θ} θn →
        IsGreatest {θ | IsRevenueMaximizer (maxLaw μ (n + 1)) θ} θn1 → θn ≤ θn1 := by sorry

end ContractMechDesigner
