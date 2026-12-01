-- Prove2me | Theorems.hex_0b.hex_0b.Thm_OfflineStochMatch_Attenuation_majorization_product
-- name    : OfflineStochMatch.Attenuation.majorization_product
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T03:21:26.713192+00:00
-- url     : https://prove2.me/theorems/0b0b5546-fedf-515a-855b-d5097e1da3f4
-- title:
--   Cumulative dominance is preserved by products of non-increasing factors
-- statement:
--   Let $A, A', B, B' : [0,1]\to\mathbb R$ be continuous functions, and assume that $A$ and $B'$ are continuously differentiable on $(0,1)$ with integrable, non-positive derivatives, i.e. $A$ and $B'$ are non-increasing, and that $A(1)\ge 0$, $B'(1)\ge 0$ (so $A, B'\ge 0$ on $[0,1]$). Suppose that $A$ dominates $A'$ and $B$ dominates $B'$ in the cumulative (majorization) sense:
--
--   $$\int_0^Z A'(x)\,dx\;\le\;\int_0^Z A(x)\,dx,\qquad \int_0^Z B'(x)\,dx\;\le\;\int_0^Z B(x)\,dx\qquad\text{for all } Z\in[0,1].$$
--
--   Then
--
--   $$\int_0^1 A'(x)\,B'(x)\,dx\;\le\;\int_0^1 A(x)\,B(x)\,dx .$$
--
--   This is the cumulative-dominance form of the integration-by-parts argument behind Proposition 1 of the source (the proof of Lemma 6, Section 3.2.2). It lets one replace the two one-sided probabilities $\Pr[\text{side } u \text{ safe}\mid \pi(e)=x]$ and $\Pr[\text{side } v \text{ safe}\mid \pi(e)=x]$ by explicit lower envelopes, as long as each envelope is dominated in cumulative integral and the remaining factor is non-negative and non-increasing in $x$.
--
--   **Formalization Note** Monotonicity is expressed through a derivative `dA` (resp. `dB'`) that is non-positive on $[0,1]$; non-negativity of $A$ and $B'$ then only needs to be assumed at $x=1$.
-- source:
--   Brubach, Grammel, Ma, MacRury, Srinivasan, Improved Guarantees for Offline Stochastic Matching via New Ordered Contention Resolution Schemes, arXiv:2106.06892v3, §3.2.2 p. 15, Proposition 1 and its use in the proof of Lemma 6 (integration by parts against a non-negative non-increasing weight), in cumulative-dominance form

import Mathlib

namespace OfflineStochMatch.Attenuation

theorem majorization_product (A A' B B' dA dB' : ℝ → ℝ)
    (hA : Continuous A) (hdA : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt A (dA x) x)
    (hdAi : IntervalIntegrable dA MeasureTheory.volume 0 1)
    (hdAn : ∀ x ∈ Set.Icc (0 : ℝ) 1, dA x ≤ 0) (hA1 : 0 ≤ A 1)
    (hB' : Continuous B') (hdB : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt B' (dB' x) x)
    (hdBi : IntervalIntegrable dB' MeasureTheory.volume 0 1)
    (hdBn : ∀ x ∈ Set.Icc (0 : ℝ) 1, dB' x ≤ 0) (hB'1 : 0 ≤ B' 1)
    (hA' : Continuous A') (hB : Continuous B)
    (hAmaj : ∀ Z ∈ Set.Icc (0 : ℝ) 1, ∫ x in (0 : ℝ)..Z, A' x ≤ ∫ x in (0 : ℝ)..Z, A x)
    (hBmaj : ∀ Z ∈ Set.Icc (0 : ℝ) 1, ∫ x in (0 : ℝ)..Z, B' x ≤ ∫ x in (0 : ℝ)..Z, B x) :
    ∫ x in (0 : ℝ)..1, A' x * B' x ≤ ∫ x in (0 : ℝ)..1, A x * B x := by sorry

end OfflineStochMatch.Attenuation
