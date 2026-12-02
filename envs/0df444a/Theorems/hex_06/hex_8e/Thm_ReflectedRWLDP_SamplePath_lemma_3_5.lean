-- Prove2me | Theorems.hex_06.hex_8e.Thm_ReflectedRWLDP_SamplePath_lemma_3_5
-- name    : ReflectedRWLDP.SamplePath.lemma_3_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:08:07.604147+00:00
-- url     : https://prove2.me/theorems/068ed3a2-a225-51d3-952c-f160caea4cde
-- title:
--   Lemma 3.5: $I_Z$ is the supremum of the finite-dimensional rates
-- statement:
--   This is Lemma 3.5 of Bazhba–Blanchet–Rhee–Zwart: the rate function $I_Z$ of the scaled cumulative cycle-reward process $\bar Z_n$ is the supremum of its finite-dimensional rate functions.
--
--   Let $\alpha = p/(p+1)\in(0,1)$, let $\lambda\ge 0$ be the long-run mean cycle reward rate, and let $B^*_0$ be the constant of Proposition 4.1. For a grid $\mathbf t = (t_0,t_1,\dots,t_k)$ with $k\ge1$ and $0=t_0<t_1<\dots<t_k\le 1$, and $y=(y_1,\dots,y_k)\in\mathbb R^k$ with the convention $y_0=0$, set $\Delta t_i=t_i-t_{i-1}$ and
--
--   $$
--   \tilde I_{\mathbf t}(y_1,\dots,y_k)=\begin{cases} B^*_0\sum_{i=1}^k \bigl(y_i-y_{i-1}-\lambda\Delta t_i\bigr)^{\alpha} & \text{if } y_i-y_{i-1}\ge\lambda\Delta t_i \text{ for all } i,\\ \infty & \text{otherwise,}\end{cases}
--   $$
--
--   the rate function of the vector $(\bar Z_n(t_1),\dots,\bar Z_n(t_k))$ obtained in the proof of Lemma 3.4. For a path $\xi\in\mathbb D[0,1]$ let
--
--   $$
--   I_Z(\xi)=\begin{cases} B^*_0\sum_{t:\,\xi(t)\ne\xi(t-)}\bigl(\xi(t)-\xi(t-)\bigr)^{\alpha} & \text{if } \xi\in\mathbb D^{(\lambda)}[0,1],\\ \infty&\text{otherwise,}\end{cases}
--   $$
--
--   as in (3.13), where $\mathbb D^{(\lambda)}[0,1]$ is the set of paths $\xi(t)=\lambda t+\zeta(t)$ on $[0,1]$ with $\zeta$ a nondecreasing pure-jump path (with the convention $\xi(0-)=0$, so $\xi(0)>0$ counts as a jump at $0$). Then, for every $\xi\in\mathbb D[0,1]$,
--
--   $$
--   \sup_{\mathbf t}\ \tilde I_{\mathbf t}\bigl(\xi(t_1),\dots,\xi(t_k)\bigr)=I_Z(\xi).
--   $$
--
--   This identity identifies the projective-limit rate function coming from the finite-dimensional LDPs (Lemma 3.3) with $I_Z$; it is the variational formula behind the upper bound of the $M_1'$ sample-path LDP for $\bar Z_n$ (Lemma 3.7).
--
--   **Formalization Note** A grid is a strictly increasing `t : Fin (k+1) → ℝ` with `t 0 = 0` and `t k ≤ 1`, `k ≥ 1`; the first increment is $\xi(t_1)-0$. Each summand is the extended nonnegative real $(\cdot)^\alpha$ of the (nonnegative) increment, and `rateY` is $I_Z$ of (3.13).
-- source:
--   Bazhba, Blanchet, Rhee, Zwart, Sample-Path Large Deviations for Unbounded Additive Functionals of the Reflected Random Walk, arXiv:2003.14381v3, p. 15, Lemma 3.5 (finite-dimensional rate from the proof of Lemma 3.4, p. 14; I_Z from (3.13), p. 14)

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

/-- **Lemma 3.5** (p. 15). For every `ξ ∈ 𝔻[0,1]`, the supremum over finite grids
`0 = t₀ < t₁ < ⋯ < t_k ≤ 1` of the rate `Ĩ_𝐭(ξ(t₁), …, ξ(t_k))` of (3.12) (with `x₀ = 0`) equals
`I_Z(ξ)` of (3.13). -/
theorem lemma_3_5 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ)
    (h : Standing P U p) (ξ : DPath 1) :
    ⨆ (k : ℕ) (t : Fin (k + 1) → ℝ) (_ : 0 < k ∧ t 0 = 0 ∧ StrictMono t ∧ t (Fin.last k) ≤ 1),
      (if ∀ i : Fin k, lam P U p * (t i.succ - t i.castSucc) ≤
          ξ (t i.succ) - (if i.val = 0 then 0 else ξ (t i.castSucc)) then
        Bstar P U p 0 * ∑ i : Fin k, ENNReal.ofReal ((ξ (t i.succ) -
          (if i.val = 0 then 0 else ξ (t i.castSucc)) - lam P U p * (t i.succ - t i.castSucc)) ^
            alpha p)
      else ⊤) = rateY P U p ξ := by
  sorry

end ReflectedRWLDP.SamplePath
