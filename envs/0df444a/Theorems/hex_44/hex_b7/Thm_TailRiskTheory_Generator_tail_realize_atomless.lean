-- Prove2me | Theorems.hex_44.hex_b7.Thm_TailRiskTheory_Generator_tail_realize_atomless
-- name    : TailRiskTheory.Generator.tail_realize_atomless
-- status  : Open
-- author  : @opfromthestart
-- created : 2026-12-13T04:40:29.440723+00:00
-- url     : https://prove2.me/theorems/44b7e652-35c7-56b0-b73f-28c99409ada6
-- title:
--   p-tail realization of a bounded risk on an atomless space (corrected single-variable lift)
-- statement:
--   On an atomless probability space $(\Omega,\mathcal F,P)$ with $p\in(0,1)$, every bounded random variable $X\in L^\infty(P)$ admits a $p$-tail lift in $L^\infty(P)$: a bounded variable $L_X$ whose distribution function is the $p$-tail law of $X$,
--
--   $$
--   \exists L_X\in L^\infty(P),\qquad P(L_X\le x)=\frac{(P(X\le x)-p)_+}{1-p}\quad\text{for all }x\in\mathbb R.
--   $$
--
--   This is the single-variable tail realization (Eq. (2) of Liu--Wang, *A Theory for Measures of Tail Risk*) underlying Theorem 1(ii): a $p$-tail pair $(\rho,\rho^*)$ evaluates $\rho^*$ on raw laws through exactly such lifts, $\rho(L_X)=\rho^*(X)$ for every lift $L_X$. The hypotheses $0<p<1$ and atomlessness are both essential: for $p\notin(0,1)$ the tail formula does not define a probability law, and on an atomic space the required mass splitting at level $p$ may be impossible.
--
--   **Formalization Note** `IsPTailOf P p L X` is the cdf identity $\mathrm{distFn}(L)=\mathrm{tailDistFn}(X)$ with `tailDistFn` Eq. (2); `Linf P` is the paper's domain $\mathcal X=L^\infty(P)$; `IsAtomless` is atomlessness in the sense of the mission's VaR-convolution setting. This statement corrects `tail_sq_self`, which omitted the atomlessness and $0<p<1$ hypotheses.
-- source:
--   Liu--Wang, A Theory for Measures of Tail Risk, Eq.(2) p.6 and Theorem 1(ii) p.9 (single-variable p-tail realization; corrected form of tail_sq_self)

import Mathlib
import Definitions.hex_4d.hex_f3.Def_TailRiskTheory_Generator_Model
open MeasureTheory ProbabilityTheory
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)

namespace TailRiskTheory.Generator

theorem tail_realize_atomless {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hP : IsAtomless P) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (X : Ω → ℝ) (hX : X ∈ Linf P) : ∃ LX ∈ Linf P, IsPTailOf P p LX X := by sorry

end TailRiskTheory.Generator
