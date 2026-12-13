-- Prove2me | Theorems.hex_12.hex_ec.Thm_TailRiskTheory_Generator_dir2_of_dom
-- name    : TailRiskTheory.Generator.dir2_of_dom
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-13T08:10:40.619792+00:00
-- url     : https://prove2.me/theorems/12ec124e-f074-5831-93a8-f1252618f8a8
-- title:
--   Direction 2 domination, conditional on an explicit dominance coupling
-- statement:
--   Let $(\rho,\rho^*)$ be a $p$-tail pair with $\rho$ monotone, $0<p<1$, with aggregation set $S_n(F_1,\dots,F_n)$ and $p$-tail aggregation set $S_n(F_1^{[p]},\dots,F_n^{[p]})$. Assume the dominance coupling: for every tail aggregate $T$ there are law-matched risks $Y_i$ ($\mathcal L(Y_i)=F_i$) and a $p$-tail preimage $W$ of $T$ (i.e. $\mathcal L(T)$ is the $p$-tail law of $W$) with $W\le\sum_i Y_i$ a.s. Then $S:=\sum_i Y_i\in S_n(F_1,\dots,F_n)$ by definition, and monotonicity of $\rho$ gives $\rho(S)\ge\rho(W)=\rho^*(T)$, the pair equation identifying the last value. Hence $\rho^*(T)\le\rho(S)$: direction 2 of Theorem 1(iii) of Liu--Wang, *A Theory for Measures of Tail Risk*, reduced to the existence of the dominance coupling, which the hypothesis `hdom` isolates explicitly.
--
--   **Formalization Note** `TailAggSet P p Xs` is $\{\sum_i Z_i : \mathrm{distFn}(Z_i)=\mathrm{tailDistFn}(X_i)\}$; `AggSet P Xs` is $\{\sum_i Y_i : \mathrm{distFn}(Y_i)=\mathrm{distFn}(X_i)\}$; `IsPTailOf P p W T` means $\mathrm{distFn}(T)=\mathrm{tailDistFn}(W)$; `IsMonotone P (Linf P) rho` is a.s.-monotonicity on $L^\infty$.
-- source:
--   Liu--Wang, A Theory for Measures of Tail Risk, Theorem 1(iii) direction 2, p.10 (reduction form)

import Mathlib
import Definitions.hex_4d.hex_f3.Def_TailRiskTheory_Generator_Model
open MeasureTheory ProbabilityTheory
namespace TailRiskTheory.Generator
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)
open StochasticOrders.Convex (ConvexOrder)

theorem dir2_of_dom {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (rho rhoStar : (Ω → ℝ) → ℝ) (hpair : IsPTailPair P p rho rhoStar)
    (hmono : IsMonotone P (Linf P) rho)
    (n : ℕ) (Xs : Fin n → Ω → ℝ) (hXs : ∀ i, Xs i ∈ Linf P)
    (hdom : ∀ T ∈ TailAggSet P p Xs, ∃ (Ys : Fin n → Ω → ℝ) (W : Ω → ℝ),
      (∀ i, Ys i ∈ Linf P ∧ ∀ x : ℝ,
        TailRiskSharing.VaRConv.distFn P (Ys i) x = TailRiskSharing.VaRConv.distFn P (Xs i) x) ∧
      W ∈ Linf P ∧ IsPTailOf P p W T ∧ (∀ᵐ ω ∂P, W ω ≤ ∑ i, Ys i ω)) :
    ∀ T ∈ TailAggSet P p Xs, ∃ S ∈ AggSet P Xs, rhoStar T ≤ rho S := by sorry

end TailRiskTheory.Generator
