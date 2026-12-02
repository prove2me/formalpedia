-- Prove2me | Theorems.hex_24.hex_66.Thm_ReflectedRWLDP_SamplePath_cycles_iid
-- name    : ReflectedRWLDP.SamplePath.cycles_iid
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:24:52.069154+00:00
-- url     : https://prove2.me/theorems/2466f3da-ac07-592c-b48a-fe8fcad64845
-- title:
--   Regeneration: the cycles $(\tau_j,W_j)$ are i.i.d.
-- statement:
--   Let $X_0=0$, $X_{m+1}=(X_m+U_{m+1})^+$ be the reflected random walk driven by i.i.d. increments $U_1,U_2,\dots$ under the standing assumptions of the paper (in particular $E(U)<0$). Let $T_0=0<T_1<T_2<\cdots$ be its successive return times to $0$. For $j\ge1$ let
--   $$
--   \tau_j=T_j-T_{j-1},\qquad W_j=\sum_{i=T_{j-1}+1}^{T_j}X_i^p
--   $$
--   be the length of the $j$-th regeneration cycle and the area under $X^p$ during it.
--
--   **Statement.** The random vectors $(\tau_j,W_j)$, $j=1,2,\dots$, are independent and identically distributed, each with the law of $(\tau_1,W_1)$.
--
--   This is the regenerative structure on which the renewal representation (2.3) of $\bar Y_n$ rests (pp. 6–7). It is used throughout Section 3: the renewal process $N$ has i.i.d. inter-arrival times $\tau_j$, and the busy-period areas $W_j$ are i.i.d. with the tail of Theorem 2.2. In the proof of Lemma 3.2 (pp. 10–11) it gives the factorisation of joint block probabilities and the Cramér estimates for $N$.
--
--   **Formalization Note** The pairs take values in $\mathbb N_\infty\times[0,\infty]$, with $\tau_j$ computed by truncated subtraction. Under the standing assumptions all $T_j$ are finite almost surely.
-- source:
--   Bazhba, Blanchet, Rhee, Zwart, Sample-Path Large Deviations for Unbounded Additive Functionals of the Reflected Random Walk, arXiv:2003.14381v3, pp. 6-7 (renewal decomposition (2.3), definitions of tau_j and W_j) and pp. 10-11 (proof of Lemma 3.2: tau_j i.i.d. light-tailed; factorisation over independent cycles)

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

/-- **Regeneration** (pp. 6–7, 10–11): the cycles `(τ_j, W_j)`, `j ≥ 1`, of the reflected random walk
(cycle lengths `τ_j = T_j − T_{j−1}` and busy-period areas `W_j`) are i.i.d. -/
theorem cycles_iid {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ)
    (h : Standing P U p) :
    ProbabilityTheory.iIndepFun (fun (j : ℕ) (ω : Ω) =>
        (retTime (chain U ω) (j + 1) - retTime (chain U ω) j, W (chain U ω) p (j + 1))) P ∧
      ∀ j : ℕ, ProbabilityTheory.IdentDistrib
        (fun ω => (retTime (chain U ω) (j + 1) - retTime (chain U ω) j, W (chain U ω) p (j + 1)))
        (fun ω => (retTime (chain U ω) 1 - retTime (chain U ω) 0, W (chain U ω) p 1)) P P := by
  sorry

end ReflectedRWLDP.SamplePath
