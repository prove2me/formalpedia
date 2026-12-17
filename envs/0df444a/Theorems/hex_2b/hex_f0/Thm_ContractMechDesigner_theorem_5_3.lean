-- Prove2me | Theorems.hex_2b.hex_f0.Thm_ContractMechDesigner_theorem_5_3
-- name    : ContractMechDesigner.theorem_5_3
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:20:30.078623+00:00
-- url     : https://prove2.me/theorems/2bf0d061-c1dd-5d56-9953-3174dd1297b2
-- title:
--   Theorem 5.3 (corrected: $U_{\mathrm{fb}}=\mathbb E[(w_{\max})^+]$, scalar price) — anonymous pricing: tight PoDM in $[e,3.448]$, PoA $e^2$, PoDM $e$ for one agent (MHR)
-- statement:
--   Under Assumption 5.1 (identical $\gamma$ and MHR law $F$ satisfying Assumption 2.3, anonymous pricing), for every $n\ge1$: $U_{\mathrm{sb}}\le3.448\,U_{\mathrm{posted}}$, $U_{\mathrm{fb}}\le e^2U_{\mathrm{posted}}$, and $U_{\mathrm{sb}}\le e\,U_{\mathrm{posted}}$ when $n=1$. For every $\varepsilon>0$ there are such instances with $U_{\mathrm{sb}}\ge(e-\varepsilon)U_{\mathrm{posted}}$, with $U_{\mathrm{fb}}\ge(e^2-\varepsilon)U_{\mathrm{posted}}$, and with $n=1$ and $U_{\mathrm{sb}}\ge(e-\varepsilon)U_{\mathrm{posted}}$.
--
--   Differences from the source:
--   - reading: 'tight' (footnote 15) → an upper bound for every admissible instance and every $n$, plus an attainment/approach clause; reason: footnote 15 defines tightness this way
--   - encoding: ratio bound PoDM $\le3.448$, PoA $\le e^2$ (footnote 16) → multiplicative inequality between the benchmark and the payoff; reason: $x/0=0$ in Lean; the multiplicative form is the ratio bound whenever the payoff is positive, which it is under Assumption 2.3
--   - correction: Definition 4.2: $U_{\mathrm{fb}}=\mathbb E[\max_i w_i]$ → $U_{\mathrm{fb}}=\mathbb E[(w_{\max})^+]$ (`firstBest`); reason: the sentence after Definition 4.2 (p. 18) and every proof (pp. 38, 40, 44, 47) use $\mathbb E[(w_{\max})^+]$; the two differ when contributions can be negative
--   - correction: Definition 5.2: 'Post a price $p\in\mathbb R^m_+$' → a scalar price $p\ge0$; reason: the price is compared with scalar costs $c_i\le p$ and paid as $p\cdot x^\dagger_i$ (pp. 20–21)
--   - reading: intermediary's optimal anonymous price $\langle t,\gamma\rangle-\theta^{(n)}_t$ → any optimal price $p\ge0$, ties among optimal prices resolved in the principal's favour (`postedUtility`); reason: the page does not settle ties; with the right-endpoint atom the largest-reserve choice leaves $U_{\mathrm{posted}}$ unattained; this is the convention of $M^\star_t$, which allocates at zero virtual value
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, Theorem 5.3, p. 22 (PDF 23); proof §C.8, p. 49 (PDF 50)

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model
import Definitions.hex_36.hex_a1.Def_ContractMechDesigner_Benchmarks

open MeasureTheory ProbabilityTheory Set

namespace ContractMechDesigner

/-- Bai, Feng, Liu, Ma and Xiao, *Contracting with a Mechanism Designer*, arXiv:2507.12054v2,
Theorem 5.3, p. 22 (PDF 23); proof in §C.8, p. 49 (PDF 50): under Assumption 5.1, if
the contribution law `F` is MHR, the tight PoDM is in `[e, 3.448]` and the tight PoA is `e^2`; if
`n = 1` the tight PoDM is `e` (ratios against `U_posted`, footnote 16).

**Formalization Note.** As Theorem 4.2 with `U_posted` (`postedPayoff`) in place of `U*`, identical
reward profiles `γ` and the constant `3.448`. -/
theorem theorem_5_3 :
    (∀ {n m : ℕ} (I : Instance n m) (γ : Fin m → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ],
      0 < n → Assumption23 μ → IsMHR μ → (∀ i, gamma I i = γ) → (∀ i, contribLaw I i = μ) →
      secondBest μ n ≤ 3.448 * postedPayoff I ∧ firstBest μ n ≤ Real.exp 2 * postedPayoff I ∧
        (n = 1 → secondBest μ n ≤ Real.exp 1 * postedPayoff I)) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ (n m : ℕ) (I : Instance n m) (γ : Fin m → ℝ) (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
        0 < n ∧ Assumption23 μ ∧ IsMHR μ ∧ (∀ i, gamma I i = γ) ∧ (∀ i, contribLaw I i = μ) ∧
        (Real.exp 1 - ε) * postedPayoff I ≤ secondBest μ n) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ (n m : ℕ) (I : Instance n m) (γ : Fin m → ℝ) (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
        0 < n ∧ Assumption23 μ ∧ IsMHR μ ∧ (∀ i, gamma I i = γ) ∧ (∀ i, contribLaw I i = μ) ∧
        (Real.exp 2 - ε) * postedPayoff I ≤ firstBest μ n) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ (n m : ℕ) (I : Instance n m) (γ : Fin m → ℝ) (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
        n = 1 ∧ Assumption23 μ ∧ IsMHR μ ∧ (∀ i, gamma I i = γ) ∧ (∀ i, contribLaw I i = μ) ∧
        (Real.exp 1 - ε) * postedPayoff I ≤ secondBest μ n) := by sorry

end ContractMechDesigner
