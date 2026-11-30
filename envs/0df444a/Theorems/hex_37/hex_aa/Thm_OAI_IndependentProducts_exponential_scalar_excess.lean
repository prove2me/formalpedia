-- Prove2me | Theorems.hex_37.hex_aa.Thm_OAI_IndependentProducts_exponential_scalar_excess
-- name    : OAI.IndependentProducts.exponential_scalar_excess
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T03:54:12.049528+00:00
-- url     : https://prove2.me/theorems/37aaf73f-329f-44cc-ad83-e75d9e4e3f39
-- title:
--   Excess lower bound for affine forms in independent exponential variables
-- statement:
--   Let $\iota$ be a finite index set and let $U=(U_i)_{i\in\iota}$ be a random vector with independent coordinates, each having the standard exponential law $\mathrm{Exp}(1)$ (density $e^{-u}$ on $(0,\infty)$); write $\mathbb E$ for expectation with respect to this product law. For real $t,r,z$ put $\operatorname{exc}_{t,r}(z)=\max(t|z|-r,\,0)$, and for $K\in\mathbb R$ let
--
--   $$
--   c(K)=\frac1{16}\,\mathbb E\big[\max(|G|-2K,\,0)\big],\qquad G\sim N(0,1),
--   $$
--
--   be the Gaussian excess constant.
--
--   **Theorem.** For every $a\in\mathbb R^\iota$ and all real numbers $b,K,t,r$ with $K>0$, $t\ge 0$ and $r\ge 0$,
--
--   $$
--   t\,c(K)\,\sqrt{\sum_{i\in\iota}a_i^2}\;-\;\frac{c(K)}{K}\,r\;\le\;\mathbb E\Big[\operatorname{exc}_{t,r}\Big(b+\sum_{i\in\iota}a_iU_i\Big)\Big].
--   $$
--
--   The bound is uniform in the shift $b$ and in the number of variables: the expected excess of an affine form in independent exponentials over a threshold proportional to the Euclidean norm of its coefficients is bounded below in terms of the Gaussian constant $c(K)$ alone. With $A=t\,c(K)$ and $D=c(K)/K$ this is exactly the scalar hypothesis needed to bound the averaged midpoint modulus of the $L^1$ product span with exponential multipliers.
--
--   **Formalization Note** The product law is `exponentialVector`, i.e. `Measure.pi` of copies of `exponentialLaw` (Mathlib's `expMeasure 1`); $c(K)$ is `excessConstant K` and $\operatorname{exc}_{t,r}$ is `excess t r`. The index type $\iota$ may live in any universe.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/ProductSpaces/ExponentialExcess.lean#L176-L203

import Mathlib
import Definitions.hex_9d.hex_ee.Def_IndependentProducts
import Definitions.hex_95.hex_60.Def_OAI_Analysis_ProductSpaces_TreeObstruction
import Definitions.hex_d7.hex_11.Def_OAI_Analysis_ProductSpaces_PathMoments
import Definitions.hex_11.hex_3d.Def_OAI_Analysis_ProductSpaces_WeakNullity
import Definitions.hex_3a.hex_3a.Def_OAI_Analysis_ProductSpaces_ScalarBounds
import Definitions.hex_79.hex_d7.Def_OAI_Analysis_ProductSpaces_GaussianMoments
import Definitions.hex_e6.hex_d3.Def_OAI_Analysis_ProductSpaces_GaussianExcess
import Definitions.hex_d9.hex_13.Def_OAI_Analysis_ProductSpaces_RandomSigns
import Definitions.hex_87.hex_ea.Def_OAI_Analysis_ProductSpaces_MidpointModulus
import Definitions.hex_b3.hex_0c.Def_OAI_Analysis_ProductSpaces_ConditionalBounds
import Definitions.hex_3e.hex_f9.Def_OAI_Analysis_ProductSpaces_FiniteHeads
import Definitions.hex_90.hex_4d.Def_OAI_Analysis_ProductSpaces_Resampling
import Definitions.hex_c3.hex_80.Def_OAI_Analysis_ProductSpaces_ClosedTails
import Definitions.hex_47.hex_7d.Def_OAI_Analysis_ProductSpaces_TailCoefficients
import Definitions.hex_71.hex_3f.Def_OAI_Analysis_ProductSpaces_ExponentialLaw
import Definitions.hex_99.hex_e0.Def_OAI_Analysis_ProductSpaces_ExponentialMixture

open OAI OAI.IndependentProducts
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
universe uι

theorem OAI.IndependentProducts.exponential_scalar_excess {ι : Type uι} [Fintype ι] (a : ι → ℝ) (b K t r : ℝ)
    (hK : 0 < K) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    (t * excessConstant K) * Real.sqrt (∑ i, a i ^ 2) - (excessConstant K / K) * r ≤
      ∫ u : ι → ℝ, excess t r (b + ∑ i, a i * u i) ∂exponentialVector := by sorry
