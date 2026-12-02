-- Prove2me | Theorems.hex_28.hex_aa.Thm_ReflectedRWLDP_SamplePath_lemma_3_7_good
-- name    : ReflectedRWLDP.SamplePath.lemma_3_7_good
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:02:07.101848+00:00
-- url     : https://prove2.me/theorems/28aab4df-32bb-53b9-ba82-8be171a613e1
-- title:
--   Lemma 3.7 (goodness) — $I_Z$ is a good rate function on $(\mathbb D[0,1],d_{M_1'})$
-- statement:
--   This is the goodness part of Lemma 3.7 of Bazhba, Blanchet, Rhee and Zwart, *Sample-path large deviations for unbounded additive functionals of the reflected random walk*.
--
--   Under the standing assumptions 2.1–2.3 with $p>0$ and $\alpha=1/(1+p)$, consider the rate function on $\mathbb D[0,1]$
--   $$I_Z(\xi)=\begin{cases}\mathcal B_0^*\displaystyle\sum_{t\in[0,1]:\,\xi(t)\neq\xi(t-)}\bigl(\xi(t)-\xi(t-)\bigr)^\alpha, & \xi\in\mathbb D^{(\lambda)}[0,1],\\ \infty, & \text{otherwise,}\end{cases}$$
--   with the convention $\xi(0-)=0$. Here $\mathbb D^{(\lambda)}[0,1]$ is the set of paths $\xi(t)=\lambda t+\zeta(t)$ with $\zeta$ a nondecreasing pure-jump path and $\zeta(0)\ge0$; $\lambda=\mathbf E W_1/\mathbf E T_1$ and $\mathcal B_0^*$ is the value of the variational problem $(\mathcal B_0)$.
--
--   Then $I_Z$ is a good rate function on $(\mathbb D[0,1],d_{M_1'})$:
--
--   1. it is lower semicontinuous: if $d_{M_1'}(\xi_k,\xi)\to0$ then $I_Z(\xi)\le\liminf_k I_Z(\xi_k)$;
--   2. for every $a\ge0$ the sublevel set $\{\xi: I_Z(\xi)\le a\}$ is (sequentially) compact for $d_{M_1'}$.
--
--   Goodness is what upgrades the finite-dimensional and projective-limit estimates to the full sample-path LDP of Lemma 3.7 and of Theorem 2.1.
--
--   **Formalization Note** Compactness is sequential compactness for the extended metric $d_{M_1'}$ (`MFGLimit.LDP.IsCompactD`).
-- source:
--   Bazhba–Blanchet–Rhee–Zwart, Sample-path large deviations for unbounded additive functionals of the reflected random walk, arXiv:2003.14381v3, Lemma 3.7 (p. 15) with I_Z of (3.13) (p. 14) = I_Y of (2.1) (p. 6)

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

/-- **Lemma 3.7, goodness of the rate** (p. 15). `I_Z = I_Y` (`rateY`, (2.1)/(3.13)) is a good rate
function on `(𝔻[0,1], d_{M₁′})`: lower semicontinuous with compact sublevel sets. -/
theorem lemma_3_7_good {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ)
    (h : Standing P U p) : MFGLimit.LDP.IsGoodRate dM1 (rateY P U p) := by sorry

end ReflectedRWLDP.SamplePath
