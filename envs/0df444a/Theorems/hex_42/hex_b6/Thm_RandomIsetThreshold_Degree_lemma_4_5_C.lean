-- Prove2me | Theorems.hex_42.hex_b6.Thm_RandomIsetThreshold_Degree_lemma_4_5_C
-- name    : RandomIsetThreshold.Degree.lemma_4_5_C
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:56:30.143183+00:00
-- url     : https://prove2.me/theorems/42b6e2de-614e-5732-b764-b04f2f73d6e6
-- title:
--   Lemma 4.5, inequality (46): chaos event
-- statement:
--   Fix an integer $r\ge2$ and $\varepsilon\in(0,1]$. There are $d_0\ge e$, $\xi_0\in(0,1/2]$ and $n_1\ge4$ such that the following holds for all $d\ge d_0$, $\xi\in(0,\xi_0]$, $n\ge n_1$, all edge-probabilities $d/n^{r-1}\le p\le 1-n^{-\xi}$, every $\kappa\in(0,1/e)$ with resampling rate $\tau=\log(1/\kappa)/(pL^r)\le1/2$, and every random function $f$ with seed $R\sim\mu$.
--
--   Let $G_0,\dots,G_T$ be the resampling path of Section 4.1 with block length $m=\lceil\log(eb)/\tau\rceil$, $K=\lceil192/\varepsilon^2\rceil$ and horizon $T=mK$; let $I_i$ be the lexicographically first independent set of $G_i$ of size at least $(1+\varepsilon)L$ to which $f(G_i,R)$ is $\varepsilon/49$-close. The chaos event $\mathcal C$ asserts that
--
--   $$\Bigl|I_{t_i+m}\setminus\bigcup_{0\le j\le i}I_{t_j}\Bigr|>\varepsilon L/2\quad\text{for all }0\le i\le K-1\text{ and }0\le t_0<\dots<t_i\le T-m.$$
--
--   With $\mathcal E$ the success event along the whole path, $\mathcal M$ the maximum-size event, $L$ the scale (1) and $\ell=\log(n^{r-1}p)$,
--
--   $$\mathbb P(\neg\mathcal C\cap\mathcal E\cap\mathcal M)\le T^{2K}e^{-\ell L/(4r(r-1))}.$$
--
--   This is the chaos estimate of Lemma 4.5: hypergraphs $m$ steps apart are nearly independent.
--
--   **Formalization Note** The statement is the third conjunct of the platform statement `lemma_4_5`, with the same quantifier order and definitions from `ResamplingPath`.
-- source:
--   Cho–Warnke, Algorithmic thresholds for finding large independent sets in random graphs, STOC 2027 submission #260, Lemma 4.5, inequality (46), p. 16; proof in Section 4.5.3, pp. 19–20

import Mathlib
import Definitions.hex_94.hex_58.Def_RandomIsetThreshold_Degree_ResamplingPath

open MeasureTheory
open scoped ENNReal BigOperators
universe u_lemma_4_5_C

namespace RandomIsetThreshold.Degree

theorem lemma_4_5_C
(r : ℕ) (hr : 2 ≤ r) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) :
    ∃ d₀ : ℝ, Real.exp 1 ≤ d₀ ∧
      ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ξ₀ ≤ 1 / 2 ∧ ∃ n₁ : ℕ, 4 ≤ n₁ ∧
      ∀ (d ξ : ℝ), d₀ ≤ d → 0 < ξ → ξ ≤ ξ₀ →
      ∀ n : ℕ, n₁ ≤ n → ∀ p : unitInterval, Regime n r p d ξ →
      ∀ κ : ℝ, 0 < κ ∧ κ < 1 / Real.exp 1 → noiseRate n r p κ ≤ 1 / 2 →
      ∀ (Ω : Type u_lemma_4_5_C) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (f : Cube n r → Ω → Vector n), SeedMeasurable f →
      let T := horizon n r p ε κ
      let K := blockCount ε
      let L := scale n r p
      let ell := Real.log ((n : ℝ) ^ (r - 1) * (p : ℝ))
      sectionProbability (n := n) (r := r) p κ μ ((eventC p ε κ f)ᶜ ∩ eventE p ε κ f ∩ eventM p ε κ) ≤
        (T : ℝ) ^ (2 * K) * Real.exp (-ell * L / (4 * (r : ℝ) * ((r : ℝ) - 1))) := by sorry
end RandomIsetThreshold.Degree
