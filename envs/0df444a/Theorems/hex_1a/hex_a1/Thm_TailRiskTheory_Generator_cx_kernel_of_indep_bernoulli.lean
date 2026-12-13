-- Prove2me | Theorems.hex_1a.hex_a1.Thm_TailRiskTheory_Generator_cx_kernel_of_indep_bernoulli
-- name    : TailRiskTheory.Generator.cx_kernel_of_indep_bernoulli
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-13T04:53:36.011878+00:00
-- url     : https://prove2.me/theorems/1aa1ac44-4fde-5537-9c50-35f3c901c25e
-- title:
--   Convex-order tail-representative kernel under an independent Bernoulli variable (gated form)
-- statement:
--   Let $(\Omega,\mathcal F,P)$ be a probability space, $p\in(0,1)$ and $A,B\in L^\infty(P)$ with $A\preceq_{cx} B$ (convex order). Suppose the space carries a Bernoulli variable $B_{01}\sim\mathrm{Bern}(p)$ independent of the pair $(A,B)$. Then there exist $p$-tail representatives $X_p,Y_p\in L^\infty(P)$ of $A$ and $B$ with $X_p\preceq_{cx}Y_p$:
--
--   $$
--   \exists\, X_p,Y_p:\quad X_p\overset{d}{=}A^{(p)},\ Y_p\overset{d}{=}B^{(p)},\ X_p\preceq_{cx}Y_p.
--   $$
--
--   The representatives are the bottom-mass mixtures with a COMMON bottom level $c\le\min(\operatorname{ess\,inf}A,\operatorname{ess\,inf}B)$: $X_p = cB_{01}+A(1-B_{01})$, $Y_p = cB_{01}+B(1-B_{01})$. Placing mass $p$ at or below the essential infimum does not change the $p$-tail law (Eq. (14) of Liu--Wang, *A Theory for Measures of Tail Risk*), so $X_p,Y_p$ are $p$-tail representatives. Moreover, for every convex test function $\varphi$, independence splits the expectations along $\{B_{01}=1\}$ and $\{B_{01}=0\}$:
--
--   $$
--   E[\varphi(X_p)] = p\,\varphi(c) + (1-p)\,E[\varphi(A)] \le p\,\varphi(c) + (1-p)\,E[\varphi(B)] = E[\varphi(Y_p)],
--   $$
--
--   using $A\preceq_{cx}B$; hence $X_p\preceq_{cx}Y_p$. The common level is essential: with different bottom levels the mass-$p$ atoms sit at different points and the order need not survive. This is the gated form of the `cxmonotone_lift_kernel` conclusion of Theorem 1(ii); the independent-Bernoulli hypothesis is the paper's implicit richness assumption, not implied by atomlessness alone.
--
--   **Formalization Note** `IsPTailOf P p X L` means $\mathrm{distFn}(L)=\mathrm{tailDistFn}(X)$ (base first, representative second); `CxOrder P X Y` is integrability plus `StochasticOrders.Convex.ConvexOrder` (expectation inequality for all convex $\varphi$ with existing expectations); `IsBernoulli P p B` is measurability, $\{0,1\}$-valuedness and $P(B=1)=p$; `Linf P` is $L^\infty(P)$.
-- source:
--   Liu--Wang, A Theory for Measures of Tail Risk, Theorem 1(ii) p.9, Eq.(14) p.7 (gated cx-monotone kernel)

import Mathlib
import Definitions.hex_4d.hex_f3.Def_TailRiskTheory_Generator_Model
open MeasureTheory ProbabilityTheory
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)

namespace TailRiskTheory.Generator

theorem cx_kernel_of_indep_bernoulli {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (A B : Ω → ℝ) (hA : A ∈ Linf P) (hB : B ∈ Linf P) (hcx : CxOrder P A B)
    (hBern : ∃ B01 : Ω → ℝ, IsBernoulli P p B01 ∧ IndepFun B01 (fun ω => (A ω, B ω)) P) :
    ∃ (Xp Yp : Ω → ℝ), Xp ∈ Linf P ∧ Yp ∈ Linf P ∧
      IsPTailOf P p Xp A ∧ IsPTailOf P p Yp B ∧ CxOrder P Xp Yp := by sorry

end TailRiskTheory.Generator
