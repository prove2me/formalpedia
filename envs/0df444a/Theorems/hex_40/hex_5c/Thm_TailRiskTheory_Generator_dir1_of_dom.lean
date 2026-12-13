-- Prove2me | Theorems.hex_40.hex_5c.Thm_TailRiskTheory_Generator_dir1_of_dom
-- name    : TailRiskTheory.Generator.dir1_of_dom
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-13T08:07:44.409566+00:00
-- url     : https://prove2.me/theorems/405c7a08-18a8-5f37-938a-80479e81cff9
-- title:
--   Direction 1 domination, conditional on an explicit dominance coupling
-- statement:
--   Let $(\rho,\rho^*)$ be a $p$-tail pair with $\rho^*$ monotone, $0<p<1$, and let $S_n(F_1,\dots,F_n)$ be the aggregation set and $S_n(F_1^{[p]},\dots,F_n^{[p]})$ the $p$-tail aggregation set. Assume the following dominance coupling exists: for every aggregate $S\in S_n(F_1,\dots,F_n)$ there are $p$-tail representatives $\widetilde X_i$ of the marginals $X_i$ (i.e. $\mathcal L(\widetilde X_i)=F_i^{[p]}$) and a $p$-tail representative $\widetilde S$ of $S$ itself with $\widetilde S\le \widetilde X_1+\dots+\widetilde X_n$ a.s. Then every aggregate is dominated in value: for all $S\in S_n(F_1,\dots,F_n)$ there is $T\in S_n(F_1^{[p]},\dots,F_n^{[p]})$ with $\rho(S)\le\rho^*(T)$, namely $T=\widetilde X_1+\dots+\widetilde X_n$.
--
--   Indeed $\rho^*(T)\ge\rho^*(\widetilde S)$ by monotonicity of $\rho^*$, and $\rho^*(\widetilde S)=\rho(S)$ since $(\rho,\rho^*)$ is a $p$-tail pair. This isolates the coupling content of direction 1 of Theorem 1(iii) of Liu--Wang, *A Theory for Measures of Tail Risk*, as the explicit hypothesis `hdom`.
--
--   **Formalization Note** `AggSet P Xs` is $\{\sum_i Y_i : Y_i\in L^\infty,\ \mathcal L(Y_i)=\mathcal L(X_i)\}$ and `TailAggSet P p Xs` replaces law-matching by `IsPTailOf P p (Xs i) (Ys i)`, i.e. $\mathrm{distFn}(Y_i)=\mathrm{tailDistFn}(X_i)$; `IsMonotone P (Linf P) rhoStar` is a.s.-monotonicity on $L^\infty$.
-- source:
--   Liu--Wang, A Theory for Measures of Tail Risk, Theorem 1(iii) direction 1, p.10 (reduction form)

import Mathlib
import Definitions.hex_4d.hex_f3.Def_TailRiskTheory_Generator_Model
open MeasureTheory ProbabilityTheory
namespace TailRiskTheory.Generator
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)
open StochasticOrders.Convex (ConvexOrder)

theorem dir1_of_dom {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (rho rhoStar : (Ω → ℝ) → ℝ) (hpair : IsPTailPair P p rho rhoStar)
    (hmonoStar : IsMonotone P (Linf P) rhoStar)
    (n : ℕ) (Xs : Fin n → Ω → ℝ) (hXs : ∀ i, Xs i ∈ Linf P)
    (hdom : ∀ S ∈ AggSet P Xs, ∃ (Zs : Fin n → Ω → ℝ) (R : Ω → ℝ),
      (∀ i, Zs i ∈ Linf P ∧ IsPTailOf P p (Xs i) (Zs i)) ∧ R ∈ Linf P ∧
      IsPTailOf P p S R ∧ (∀ᵐ ω ∂P, R ω ≤ ∑ i, Zs i ω)) :
    ∀ S ∈ AggSet P Xs, ∃ T ∈ TailAggSet P p Xs, rho S ≤ rhoStar T := by sorry

end TailRiskTheory.Generator
