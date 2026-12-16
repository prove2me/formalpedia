-- Prove2me | Theorems.hex_05.hex_cc.Thm_Chemotaxis_Paper3_Lemma_A_6_direct
-- name    : Chemotaxis.Paper3.Lemma_A_6_direct
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:18:10.135885+00:00
-- url     : https://prove2.me/theorems/05cc7dce-3ae9-534c-9700-a8427f71a477
-- title:
--   Conditional power difference inequality for positive scalars
-- statement:
--   Let $\alpha$ and $\gamma$ be positive real exponents, and let $u_*>0$ be a fixed real reference value. The estimate is conditional on $2\gamma\leq\alpha+1$, which requires twice the exponent in the squared power difference to be no greater than one plus the exponent in the product on the right. Under this condition, every real $u>0$ satisfies
--   $$
--   (u^\gamma-u_*^\gamma)^2\leq C_{\alpha,\gamma}\,u_*^{2\gamma-\alpha-1}(u-u_*)(u^\alpha-u_*^\alpha).
--   $$
--   The coefficient $C_{\alpha,\gamma}$ depends only on the two exponents and is given by
--   $$
--   C_{\alpha,\gamma}=\begin{cases}
--   \dfrac{(\alpha+1)^2}{4\alpha} & \text{if } \alpha<1,\\
--   1 & \text{if } \alpha\geq1 \text{ and } \gamma\leq1,\\
--   \dfrac{\gamma^2}{2\gamma-1} & \text{if } \alpha\geq1 \text{ and } \gamma>1.
--   \end{cases}
--   $$
--
--   This scalar estimate controls the squared difference of the $\gamma$-powers by the product of the original difference and the difference of the $\alpha$-powers, with the explicit reference-value factor $u_*^{2\gamma-\alpha-1}$.
--
--   See also Chen–Ruau–Shen II (arXiv 2604.02599v1), Lemma A.6, PDF p. 45.
-- source:
--   Chemotaxis/Paper3/PersistenceAndStabilityCriteria.lean, lines 2875-2890, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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

open Filter Topology
open Chemotaxis
open Chemotaxis.Paper3
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1

theorem Chemotaxis.Paper3.Lemma_A_6_direct
    {alpha gamma uStar : ℝ}
    (halpha : 0 < alpha) (hgamma : 0 < gamma)
    (hrel : 2 * gamma ≤ alpha + 1) (huStar : 0 < uStar) :
    PowerDifferenceInequality (CAlphaGamma alpha gamma) alpha gamma uStar := by sorry
