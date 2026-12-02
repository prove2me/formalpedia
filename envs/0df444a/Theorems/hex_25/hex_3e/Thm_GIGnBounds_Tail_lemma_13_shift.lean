-- Prove2me | Theorems.hex_25.hex_3e.Thm_GIGnBounds_Tail_lemma_13_shift
-- name    : GIGnBounds.Tail.lemma_13_shift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:50:02.637432+00:00
-- url     : https://prove2.me/theorems/253eadee-f028-5d6f-824a-4914fd38f756
-- title:
--   Lemma 13 (shifted) — supremum of the centred pooled renewal increment over a short interval
-- statement:
--   Let $\{\mathcal N_{e,i},1\le i\le n\}$ be $n\ge1$ mutually independent equilibrium renewal processes whose renewal intervals are distributed as a nonnegative random variable $S$ with $\mathbb E[S]=1$, with counting processes $N_{e,i}(t)$. Suppose that for some constants $C_2>0$ and $r_2>2$:
--
--   (i) for all $t\in[\frac2n,1]$,
--   $$\mathbb E\Big[\Big|\sum_{i=1}^nN_{e,i}(t)-nt\Big|^{r_2}\Big]\le C_2(nt)^{r_2/2}.$$
--
--   Then for every starting time $a\ge0$, all $t_0\in[0,1]$ and all $x\ge4$,
--   $$\mathbb P\Big(\sup_{t\in[0,t_0]}\Big(nt-\sum_{i=1}^n\big(N_{e,i}(a+t)-N_{e,i}(a)\big)\Big)\ge x\Big)\le .8\times\Big(5.7\,\frac{r_2+1}{\frac{r_2}2-1}\Big)^{r_2+1}C_2(nt_0)^{r_2/2}x^{-r_2}.$$
--
--   For $a=0$ this is exactly Lemma 13 of the paper, since $N_{e,i}(0)=0$ almost surely. The version with a general starting time $a$ is what the paper uses inside the proof of Lemma 11 (via stationary increments of the pooled equilibrium renewal process); it supplies condition 2 of the variant [Lemma 11](GIGnBounds.Tail.lemma_11_shift) in the proof of Lemma 4.
--
--   **Formalization Note** The processes are given by a `ServiceFamily`; the supremum is the extended-real `supUpTo` of the mission's setting file, and the moment in (i) is a lower Lebesgue integral.
-- source:
--   Y. Li and D. A. Goldberg, Simple and explicit bounds for multi-server queues with 1/(1−ρ) scaling, arXiv:1706.04628v3, https://arxiv.org/abs/1706.04628v3, §7.2.2, p. 35, Lemma 13 (proof in supplemental appendix §8.11.3, pp. 68–69), stated for increments started at an arbitrary time a ≥ 0 as used in the proof of Lemma 11 (§8.10, pp. 62–65)

import Mathlib
import Definitions.hex_d9.hex_7d.Def_GIGnBounds_Tail_Setting

open MeasureTheory ProbabilityTheory

namespace GIGnBounds.Tail

theorem lemma_13_shift (n : ℕ) (hn : 1 ≤ n) (μS : Measure ℝ) [IsProbabilityMeasure μS]
    (hS : IsTimeLaw μS) (hS1 : mean μS = 1)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ServiceFamily Ω P n μS) (C₂ r₂ : ℝ) (hC₂ : 0 < C₂) (hr₂ : 2 < r₂)
    (hii : ∀ t : ℝ, 2 / (n : ℝ) ≤ t → t ≤ 1 →
      ∫⁻ ω, ENNReal.ofReal (|∑ i, (F.Ne i ω t : ℝ) - n * t| ^ r₂) ∂P ≤
        ENNReal.ofReal (C₂ * ((n : ℝ) * t) ^ (r₂ / 2)))
    (a : ℝ) (ha : 0 ≤ a) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (ht₀' : t₀ ≤ 1) (x : ℝ) (hx : 4 ≤ x) :
    P.real {ω | (x : EReal) ≤ supUpTo (fun t => (n : ℝ) * t -
        (∑ i, (F.Ne i ω (a + t) : ℝ) - ∑ i, (F.Ne i ω a : ℝ))) t₀} ≤
      8 / 10 * (57 / 10 * (r₂ + 1) / (r₂ / 2 - 1)) ^ (r₂ + 1) * C₂ * ((n : ℝ) * t₀) ^ (r₂ / 2) *
        x ^ (-r₂) := by sorry

end GIGnBounds.Tail
