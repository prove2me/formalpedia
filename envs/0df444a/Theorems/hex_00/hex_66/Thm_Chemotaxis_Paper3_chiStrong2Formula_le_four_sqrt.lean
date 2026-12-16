-- Prove2me | Theorems.hex_00.hex_66.Thm_Chemotaxis_Paper3_chiStrong2Formula_le_four_sqrt
-- name    : Chemotaxis.Paper3.chiStrong2Formula_le_four_sqrt
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:18:12.070137+00:00
-- url     : https://prove2.me/theorems/0066921b-bc2d-511c-8aab-652cc308ca6a
-- title:
--   Explicit upper bound for the second strong-threshold coefficient at the positive equilibrium
-- statement:
--   Let $\alpha,\gamma,m,\mu,\nu>0$, $\beta\ge0$, $a,b>0$ be parameters of the logistic chemotaxis system, where $a$ and $b$ are the growth and crowding rates, $\alpha$ the crowding exponent, $m$ the exponent of the density in the flux, $\beta$ the signal saturation exponent, $\mu$ and $\nu$ the signal decay and production rates and $\gamma$ the production exponent. Assume
--   $$
--   m\ge1,\qquad 2\gamma\le\alpha+1 .
--   $$
--   Let
--   $$
--   u_*=\Big(\frac ab\Big)^{1/\alpha},\qquad v_*=\frac\nu\mu\,u_*^{\gamma}
--   $$
--   be the coordinates of the positive spatially constant equilibrium. The threshold coefficient is defined through the following quantities. Put $\Theta(s)=s^{s}(1+s)^{-(1+s)}$, and
--   $$
--   \bar\chi=\begin{cases}\dfrac{a}{2\mu\,\Theta(\beta-1)},& m=1,\\[2mm]\dfrac{b}{\mu\,\Theta(\beta-1)},& m\ne1,\end{cases}
--   \qquad
--   \underline v=\begin{cases}\dfrac\nu\mu\Big(\dfrac a{2b}\Big)^{\gamma/\alpha},& m=1,\\[2mm]\dfrac\nu\mu\Big(\min\Big\{1,\Big(\dfrac a{2b}\Big)^{\max\{1/(m-1),\,1/\alpha\}}\Big\}\Big)^{\gamma},& m\ne1.\end{cases}
--   $$
--   For $\beta<1$ the power of a negative base in $\Theta(\beta-1)$ is understood through the usual extension $x^{y}=e^{y\ln|x|}\cos(\pi y)$. Put also
--   $$
--   C_{\alpha\gamma}=\begin{cases}\dfrac{(\alpha+1)^2}{4\alpha},&\alpha<1,\\[2mm] 1,&\alpha\ge1,\ \gamma\le1,\\[1mm] \dfrac{\gamma^{2}}{2\gamma-1},&\alpha\ge1,\ \gamma>1,\end{cases}
--   \qquad
--   \chi_{2}=\min\left\{\bar\chi,\ \sqrt{\frac{16\,b\,(1+\underline v)^{2\beta}\,\mu}{(2m-1)\,\nu^{2}\,C_{\alpha\gamma}\,u_*^{\,2\gamma-\alpha+2m-2}}}\right\}.
--   $$
--   Then
--   $$
--   \chi_{2}\le\frac{(1+v_*)^{\beta}}{\nu\,\gamma\,u_*^{\,m+\gamma-1}}\cdot4\sqrt{a\,\alpha\,\mu}.
--   $$
--
--   The result is an inequality between explicit functions of the parameters and involves no solution of the equation. Since $\chi_2$ is a minimum of two expressions, it is bounded above by the stated closed-form majorant in the parameter range $m\ge1$, $2\gamma\le\alpha+1$.
-- source:
--   Chemotaxis/Paper3/ThresholdOrdering.lean, lines 365-458, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_87.hex_11.Def_Chemotaxis_Paper3_PersistenceAndStabilityCriteria
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis
open Chemotaxis.Paper3
open Chemotaxis.Paper2 (chiBeta)

theorem Chemotaxis.Paper3.chiStrong2Formula_le_four_sqrt
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) (hm : 1 ≤ p.m)
    (hαγ : 2 * p.γ ≤ p.α + 1) :
    chiStrong2Formula p (positiveEquilibrium p hab).1 ≤
      ((1 + (positiveEquilibrium p hab).2) ^ p.β /
          (p.ν * p.γ * (positiveEquilibrium p hab).1 ^ (p.m + p.γ - 1))) *
        (4 * Real.sqrt (p.a * p.α * p.μ)) := by sorry
