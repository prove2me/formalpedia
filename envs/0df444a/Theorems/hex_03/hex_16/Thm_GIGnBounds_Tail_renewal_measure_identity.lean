-- Prove2me | Theorems.hex_03.hex_16.Thm_GIGnBounds_Tail_renewal_measure_identity
-- name    : GIGnBounds.Tail.renewal_measure_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:10:42.838206+00:00
-- url     : https://prove2.me/theorems/03164fb9-3d3f-5358-b95e-47707e6494dd
-- title:
--   Renewal measure of the equilibrium renewal process is $\mu_S\cdot$Lebesgue
-- statement:
--   **Renewal measure of an equilibrium renewal process.**
--
--   Let $S$ be a nonnegative random variable with law $\mu_S$ and $0<\mathbb E[S]<\infty$, and write $\mu_S^{\mathrm{rate}}=1/\mathbb E[S]$. Let $R, S_0, S_1, \dots$ be mutually independent random variables, where $R$ has the equilibrium distribution of $S$, i.e. density $z\mapsto \mathbb P(S>z)/\mathbb E[S]$ on $(0,\infty)$, and each $S_j$ has law $\mu_S$. The renewal epochs of the equilibrium renewal process are
--   $$T_k = R + \sum_{j=0}^{k-1} S_j,\qquad k=0,1,2,\dots$$
--   Then for every measurable $h:\mathbb R\to[0,\infty]$,
--   $$\sum_{k=0}^{\infty}\mathbb E\big[h(T_k)\big]=\frac{1}{\mathbb E[S]}\int_0^\infty h(u)\,du .$$
--
--   In words: the renewal measure $\sum_k \mathbb P(T_k\in\cdot)$ of the equilibrium (stationary) renewal process is exactly $1/\mathbb E[S]$ times Lebesgue measure on $(0,\infty)$. Taking $h=\mathbf 1_{(a,b]}$ gives $\mathbb E[N_e(b)-N_e(a)]=(b-a)/\mathbb E[S]$; in particular $\mathbb E[N_e(t)]=t/\mathbb E[S]$, the fact used throughout the paper for equilibrium renewal processes, and it is the main ingredient of the stationarity of increments of $N_e$.
--
--   **Formalization Note.** The process is given by a family `Y : Option ℕ → Ω → ℝ`, with `Y none` the first interval $R$ (law `eqLaw μS`) and `Y (some j)` the interval $S_j$ (law `μS`), mutually independent (`iIndepFun`). The rate is `rate μS = (mean μS)⁻¹`, and the integrals are lower Lebesgue integrals in $[0,\infty]$.
-- source:
--   Li & Goldberg, Simple and explicit bounds for multi-server queues with 1/(1-rho) scaling, arXiv:1706.04628v3, p. 7 (equilibrium renewal processes; stationarity of N_e used in proofs of Lemmas 12-13, p. 27). Classical: Asmussen, Applied Probability and Queues (2nd ed.), Ch. V, Sec. 3 (stationary renewal processes).

import Mathlib
import Definitions.hex_d9.hex_7d.Def_GIGnBounds_Tail_Setting

open MeasureTheory ProbabilityTheory

namespace GIGnBounds.Tail

theorem renewal_measure_identity (μS : Measure ℝ) [IsProbabilityMeasure μS] (hS : IsTimeLaw μS)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Option ℕ → Ω → ℝ) (hY : ∀ o, Measurable (Y o)) (hind : iIndepFun Y P)
    (h0 : P.map (Y none) = eqLaw μS) (h1 : ∀ j, P.map (Y (some j)) = μS)
    (h : ℝ → ENNReal) (hh : Measurable h) :
    ∑' k, ∫⁻ ω, h (Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω) ∂P =
      ENNReal.ofReal (rate μS) * ∫⁻ u in Set.Ioi 0, h u := by sorry

end GIGnBounds.Tail
