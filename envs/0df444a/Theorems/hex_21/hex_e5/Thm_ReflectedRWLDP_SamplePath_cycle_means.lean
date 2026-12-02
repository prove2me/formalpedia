-- Prove2me | Theorems.hex_21.hex_e5.Thm_ReflectedRWLDP_SamplePath_cycle_means
-- name    : ReflectedRWLDP.SamplePath.cycle_means
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:31:46.403617+00:00
-- url     : https://prove2.me/theorems/21e5396b-1b3b-5044-9ecd-6f5986b04fb8
-- title:
--   Finite cycle means: $1\le E\tau_1<\infty$, $EW_1<\infty$
-- statement:
--   Let $X_0=0$, $X_{m+1}=(X_m+U_{m+1})^+$ be the reflected random walk driven by i.i.d. increments $U_1,U_2,\dots$ under the standing assumptions of the paper. Let $T_0=0<T_1<T_2<\cdots$ be its successive return times to $0$, and for $j\ge1$ put $\tau_j=T_j-T_{j-1}$ and $W_j=\sum_{i=T_{j-1}+1}^{T_j}X_i^p$. The pairs $(\tau_j,W_j)$ are i.i.d. Let $N(t)=\sup\{j: T_j\le t\}$ be the associated renewal counting process, and let $\alpha=1/(1+p)$.
--
--   **Statement.** The first cycle has finite means:
--   $$
--   1\le E\tau_1<\infty,\qquad E W_1<\infty .
--   $$
--
--   These are the moments that appear in the law of large numbers for the renewal process and the cycle areas. In particular $\lambda=EW_1/E\tau_1$ is the mean slope of the limit of $\bar Y_n$ (p. 6), and the Weibull tail of Theorem 2.2 is centred at $nEW_1$ in Result B.1 (proof of Lemma 3.2, p. 11).
--
--   **Formalization Note** The means are lower Lebesgue integrals in $[0,\infty]$, and $\tau_1$ is $\mathbb N_\infty$-valued.
-- source:
--   Bazhba, Blanchet, Rhee, Zwart, Sample-Path Large Deviations for Unbounded Additive Functionals of the Reflected Random Walk, arXiv:2003.14381v3, pp. 6 (definition of lambda = E W_1 / E tau_1) and 10-11 (proof of Lemma 3.2)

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

/-- **Finite cycle means** (pp. 6, 10–11): the first regeneration time `τ₁ = T₁` satisfies
`1 ≤ E τ₁ < ∞`, and the first busy-period area has `E W₁ < ∞`. -/
theorem cycle_means {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ)
    (h : Standing P U p) :
    1 ≤ ∫⁻ ω, ENat.toENNReal (retTime (chain U ω) 1) ∂P ∧
      ∫⁻ ω, ENat.toENNReal (retTime (chain U ω) 1) ∂P < ⊤ ∧
      ∫⁻ ω, W (chain U ω) p 1 ∂P < ⊤ := by
  sorry

end ReflectedRWLDP.SamplePath
