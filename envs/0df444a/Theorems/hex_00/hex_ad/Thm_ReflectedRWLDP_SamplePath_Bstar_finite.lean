-- Prove2me | Theorems.hex_00.hex_ad.Thm_ReflectedRWLDP_SamplePath_Bstar_finite
-- name    : ReflectedRWLDP.SamplePath.Bstar_finite
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:33:00.159135+00:00
-- url     : https://prove2.me/theorems/00ad22c9-b37c-5f3e-999f-bc1a64f70bda
-- title:
--   $B^*_y<\infty$ for every $y\ge0$
-- statement:
--   Let $U$ be the generic increment of the random walk, with mean $\mu=E(U)<0$, cumulant generating function $\Lambda(\theta)=\log E(e^{\theta U})$, Legendre transform $\Lambda^*$, and $\theta_+>0>\theta_-$ as in Assumption 2.1. For $p>0$ let $\bar y=(|\mu|(p+1))^{\alpha}$ with $\alpha=1/(1+p)$. For $y\ge0$, $\mathcal B_y$ is the set of paths $\xi$ of bounded variation on $[0,\infty)$ with $\xi(0)=y$ and $\int_0^{\mathcal T(\xi)}\Psi(\xi)(s)^p\,ds\ge1$, where $\Psi$ is the reflection map and $\mathcal T(\xi)$ is the first return time of $\Psi(\xi)$ to $0$. The cost is
--   $$
--   I_y(\xi)=\int_0^{\mathcal T(\xi)}\Lambda^*\bigl(\dot\xi^{(a)}(s)\bigr)\,ds+\theta_+\,\xi^{(u)}(\mathcal T(\xi))+|\theta_-|\,\xi^{(d)}(\mathcal T(\xi)),
--   $$
--   and $B^*_y=\inf_{\xi\in\mathcal B_y}I_y(\xi)$ is the optimal value of problem $(\mathcal B_y)$ (p. 6).
--
--   **Statement.** For every $y\ge0$,
--   $$
--   B^*_y<\infty .
--   $$
--
--   The paper notes this at the start of the proof of Proposition 4.1 (iii) by exhibiting one path in $\mathcal B_y$ with finite cost. Finiteness of $B^*_0$ is what makes the rate functions $I_Z$, $I_S$ and $I_{\mathbf t}$ nondegenerate.
-- source:
--   Bazhba, Blanchet, Rhee, Zwart, Sample-Path Large Deviations for Unbounded Additive Functionals of the Reflected Random Walk, arXiv:2003.14381v3, pp. 27-28, proof of Proposition 4.1 (iii), first sentence (B*_y < ∞ via an explicit path)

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

/-- `B*_y < ∞` for every `y ≥ 0` (proof of Proposition 4.1 (iii), pp. 27–28): some path from `y` has
finite cost and area at least `1`. -/
theorem Bstar_finite {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ)
    (h : Standing P U p) (y : ℝ) (hy : 0 ≤ y) : Bstar P U p y < ⊤ := by
  sorry

end ReflectedRWLDP.SamplePath
