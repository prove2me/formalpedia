-- Prove2me | Theorems.hex_22.hex_e3.Thm_MultiunitProphetEVT_proposition_4_2
-- name    : MultiunitProphetEVT.proposition_4_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:59:41.89957+00:00
-- url     : https://prove2.me/theorems/22e36092-f16b-514a-ae54-481fca7b0e94
-- title:
--   Proposition 4.2 — $|apx_k(F)-(1-\frac{\gamma(1-\gamma)}2\frac{\log k}k)|\le M'/k$ (corrected: non-degenerate extreme value condition)
-- statement:
--   Suppose $\gamma\in(0,1)$ in Theorem 4.1 ($F$ continuous over $\mathbb R_+$, $F\in D_\gamma$). Then there is $M'\in\mathbb R$ with
--   $$\Big|apx_k(F)-\Big(1-\frac{\gamma(1-\gamma)}2\,\frac{\log k}k\Big)\Big|\le\frac{M'}k\qquad\text{for every }k\ge1.$$
--
--   Differences from the source:
--   - encoding: F a distribution over R+ → μ a probability measure on ℝ with μ(−∞, 0) = 0; reason: Lean convention; the same laws
--   - correction: F satisfies the extreme value condition (Definition 2.1: (M_n − b_n)/a_n converges in distribution) with index γ → InD μ (evdCDF γ): a_n > 0 and F^n(a_n x + b_n) → G_γ(x) for every x; reason: Definition 2.1 as printed omits non-degeneracy and a_n > 0, so every F satisfies it (b_n = 0, a_n → ∞ gives the limit δ_0) and 'the extreme value index γ' is undefined; the paper's own eqs. (2)–(3) and the class D_γ (PDF 5) fix the intended reading; no law with a non-degenerate limit is excluded (the location-scale family is absorbed into a_n, b_n)
--   - reading: the statement does not repeat continuity of F → Continuous (cdf μ); reason: Section 4's standing assumption 'Specifically, suppose F is continuous' (p. 8, PDF 8) governs every CE result
--   - encoding: apx_k(F) as a number → every L with V^ce(n,k)/µ_{n,k} → L; reason: apx_k(F) is defined as that limit (p. 8); Theorem 4.1 gives its existence, so the two readings agree
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, Proposition 4.2, p. 8 (PDF 8)

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_69.hex_ab.Def_MultiunitProphetEVT_CEValue
import Definitions.hex_e0.hex_a3.Def_MultiunitProphetEVT_Prophet

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

/-- **Proposition 4.2** (Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value
Asymptotics, arXiv:2602.18756v2, Proposition 4.2, p. 8 (PDF 8)). Suppose `γ ∈ (0, 1)` in
Theorem 4.1. Then there is a constant `M' ∈ ℝ` with
`|apx_k(F) − (1 − γ(1 − γ)/2 · (log k)/k)| ≤ M'/k` for every `k ≥ 1`.

**Formalization Note.** Hypotheses of Theorem 4.1 (with `F` continuous, Section 4) and
`γ ∈ (0, 1)` (finite mean implied). `apx_k(F)` is any limit `L` of `V^ce(n, k)/µ_{n,k}`
(Theorem 4.1 gives existence). `M'` is chosen after `F`; natural logarithm. -/
theorem proposition_4_2 (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hcont : Continuous (fun x : ℝ => cdf μ x))
    (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) :
    ∃ M' : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ L : ℝ,
      Tendsto (fun n : ℕ => ceVal μ n k / prophetVal μ n k) atTop (nhds L) →
      |L - (1 - γ * (1 - γ) / 2 * (Real.log k / k))| ≤ M' / k := by sorry

end MultiunitProphetEVT
