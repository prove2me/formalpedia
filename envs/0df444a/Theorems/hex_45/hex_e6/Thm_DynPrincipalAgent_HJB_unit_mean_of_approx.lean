-- Prove2me | Theorems.hex_45.hex_e6.Thm_DynPrincipalAgent_HJB_unit_mean_of_approx
-- name    : DynPrincipalAgent.HJB.unit_mean_of_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T04:54:31.680978+00:00
-- url     : https://prove2.me/theorems/45e6e338-0bf1-5a9a-883b-04646ae97f09
-- title:
--   Unit mean passes to the limit under level-set domination (two-level approximation)
-- statement:
--   Let $(\Omega,\mathcal F,\mu)$ be a finite measure space and let $Y_n$, $X_{n,N}$ ($n,N\in\mathbb N$) and $Z$ be measurable functions $\Omega\to[0,\infty]$. Assume
--
--   1. $\int Y_n\,d\mu=1$ for every $n$, and $Y_n\to Z$ $\mu$-almost everywhere;
--   2. for every $n$ there is a subsequence $N_k$ with $X_{n,N_k}\to Y_n$ $\mu$-almost everywhere;
--   3. there is a constant $L<\infty$ such that for all $n,N$ and every level $c\in[0,\infty]$,
--   $$\int_{\{X_{n,N}>c\}}X_{n,N}\,d\mu\;\le\;L\int_{\{X_{n,N}>c\}}Z\,d\mu .$$
--
--   Then
--   $$\int Z\,d\mu=1 .$$
--
--   This is the uniform-integrability step of Kazamaki's criterion, in a form suited to a double localization. In the application, $Z$ is the stochastic exponential $\mathcal E(\int\beta\,dB)_T$ of a BMO integrand, $Y_n$ the exponential with the quadratic variation cut at level $n$ (which has unit mean by Novikov), and $X_{n,N}$ the exponential stopped at grid-valued stopping times approximating the cut. Condition 3 is the Jensen-type domination $Z_\tau\le e^{K/2}\,\mathbb E[Z_T\mid\mathcal F_\tau]$ coming from the BMO bound.
--
--   **Formalization Note** Functions take values in $[0,\infty]$ and integrals are lower Lebesgue integrals.
-- source:
--   N. Kazamaki, Continuous Exponential Martingales and BMO, Lecture Notes in Math. 1579, Springer 1994, proof of Theorem 2.3 (uniform integrability of the stopped exponentials); used for Lemma 2.5 (BMO / Girsanov step) in J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3.

import Mathlib

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace DynPrincipalAgent.HJB
theorem unit_mean_of_approx {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : ℕ → Ω → ℝ≥0∞} {X : ℕ → ℕ → Ω → ℝ≥0∞} {Z : Ω → ℝ≥0∞}
    (hY : ∀ n, Measurable (Y n)) (hX : ∀ n N, Measurable (X n N))
    (hZ : Measurable Z) (h1 : ∀ n, ∫⁻ ω, Y n ω ∂μ = 1)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => Y n ω) atTop (𝓝 (Z ω)))
    (hlimX : ∀ n, ∃ ns : ℕ → ℕ, ∀ᵐ ω ∂μ, Tendsto (fun k => X n (ns k) ω) atTop (𝓝 (Y n ω)))
    {L : ℝ≥0∞} (hL : L ≠ ⊤)
    (hdom : ∀ n N (c : ℝ≥0∞), ∫⁻ ω in {ω | c < X n N ω}, X n N ω ∂μ ≤
      L * ∫⁻ ω in {ω | c < X n N ω}, Z ω ∂μ) :
    ∫⁻ ω, Z ω ∂μ = 1 := by sorry
end DynPrincipalAgent.HJB
