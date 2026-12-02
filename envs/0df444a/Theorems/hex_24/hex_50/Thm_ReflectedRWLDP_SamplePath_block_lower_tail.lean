-- Prove2me | Theorems.hex_24.hex_50.Thm_ReflectedRWLDP_SamplePath_block_lower_tail
-- name    : ReflectedRWLDP.SamplePath.block_lower_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:38:19.383575+00:00
-- url     : https://prove2.me/theorems/24509ad0-2b35-53a7-b279-08b47ae3c6ca
-- title:
--   Lower tail of a renewal block of areas (Lemma 3.3, Case 2)
-- statement:
--   Let $X_0=0$, $X_{m+1}=(X_m+U_{m+1})^+$ be the reflected random walk under the standing assumptions of the paper (i.i.d. increments with negative mean and light, exponential-type tails, Assumptions 2.1–2.3), let $T_0=0<T_1<T_2<\dots$ be its successive returns to $0$, $N(t)=\max\{k\ge0: T_k\le t\}$ the renewal counting process, and
--   $$W_j=\sum_{i=T_{j-1}+1}^{T_j} X_i^{p}$$
--   the area under $X^p$ during the $j$-th regeneration cycle. Let $\alpha=1/(1+p)$ and $\lambda=\mathbb E[W_1]/\mathbb E[T_1]$.
--
--   For all reals $0\le s<t$ and every $b<\lambda (t-s)$,
--   $$\limsup_{n\to\infty}\frac{1}{n^{\alpha}}\log \mathbb P\Big(\sum_{j=N(ns)+1}^{N(nt)} W_j<n b\Big)=-\infty .$$
--
--   This is the estimate used in Case 2 of the proof of Lemma 3.3 (p. 14), where it is derived from Result B.1: the probability that a block of regeneration cycles has total area markedly below its mean $\lambda n(t-s)$ decays faster than any $e^{-c n^{\alpha}}$. In the LDP of Lemma 3.3 it shows that block vectors with some coordinate below $\lambda\Delta t_i$ carry rate $+\infty$.
--
--   **Formalization Note** The block sum is taken in $[0,\infty]$ and compared with $\mathrm{ENNReal.ofReal}(nb)$ (so for $b\le0$ the event is empty); `speedLog s q` is $s^{-1}\log q$ in the extended reals and $-\infty$ is `⊥`.
-- source:
--   Bazhba, Blanchet, Rhee, Zwart, Sample-Path Large Deviations for Unbounded Additive Functionals of the Reflected Random Walk, arXiv:2003.14381v3, p. 14, proof of Lemma 3.3, Case 2 (display after 'For Case 2, note that by Result B.1'); Result B.1 in Appendix B, p. 37

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_8f.hex_cc.Def_MFGLimit_LDP_LDP
import Definitions.hex_21.hex_1a.Def_ReflectedRWLDP_SamplePath_PathSpace
import Definitions.hex_d1.hex_c6.Def_ReflectedRWLDP_SamplePath_LDP
import Definitions.hex_90.hex_0c.Def_ReflectedRWLDP_SamplePath_Model
import Definitions.hex_fd.hex_1c.Def_ReflectedRWLDP_SamplePath_RateFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

/-- **Lower tail of a renewal block** (Lemma 3.3, Case 2, p. 14, via Result B.1): for `0 ≤ s < t` and
`b < λ(t − s)`, `limsup_n n^{-α} log P(∑_{j=N(ns)+1}^{N(nt)} W_j < n b) = −∞`. -/
theorem block_lower_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ)
    (h : Standing P U p) (s t b : ℝ) (hs : 0 ≤ s) (hst : s < t) (hb : b < lam P U p * (t - s)) :
    limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
        (P {ω | ∑ j ∈ Finset.Ioc (Ncount (chain U ω) (n * s)) (Ncount (chain U ω) (n * t)),
          W (chain U ω) p j < ENNReal.ofReal (n * b)})) atTop = ⊥ := by sorry

end ReflectedRWLDP.SamplePath
