-- Prove2me | Theorems.hex_0a.hex_d6.Thm_OAI_GaussianPropeller_Cap_moment_rearrange
-- name    : OAI.GaussianPropeller.Cap.moment_rearrange
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T06:43:42.409602+00:00
-- url     : https://prove2.me/theorems/0ad622e5-a0bc-4e68-a086-951a8848d652
-- title:
--   Rearrangement bound for the first coordinate moment of a cone
-- statement:
--   Let $Y$ be a standard Gaussian vector in $\mathbb R^n$, $p$ the standard normal tail probability and $\varphi$ the standard normal density. Let $P_n(a)=\mathbb E\,p(a|Y|)$ and $M_n(a)=\mathbb E\,\varphi(a|Y|)$; in $\mathbb R^{n+1}$, $P_n(a)$ is the Gaussian measure of the cone $\{x:a|(x_1,\dots,x_n)|<x_0\}$ and $M_n(a)$ is its first moment $\int x_0$. A set $K$ is a cone if $rx\in K\iff x\in K$ for all $r>0$. Let $K\subseteq\mathbb R^{n+1}$ be a measurable cone and $a\ge0$, and put $\rho=R(n+1,\frac12)/R(n,\frac12)$. Then
--   $$
--   \int_Kx_0\,d\gamma\le M_n(a)+\frac a{\sqrt{1+a^2}}\,\rho\,\bigl(\gamma(K)-P_n(a)\bigr).
--   $$
--
--   Among cones of given mass, the circular cone around the axis has the largest first moment.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Probability/GaussianPropeller/CapBounds.lean#L145-L178

import Mathlib
import Definitions.hex_46.hex_44.Def_GaussianPropeller
import Definitions.hex_e2.hex_23.Def_OAI_Probability_GaussianPropeller_Moments
import Definitions.hex_0a.hex_25.Def_OAI_Probability_GaussianPropeller_Dual
import Definitions.hex_2c.hex_51.Def_OAI_Probability_GaussianPropeller_Deletion
import Definitions.hex_59.hex_fd.Def_OAI_Probability_GaussianPropeller_Translation
import Definitions.hex_0d.hex_f3.Def_OAI_Probability_GaussianPropeller_HeatConvolution
import Definitions.hex_df.hex_70.Def_OAI_Probability_GaussianPropeller_Quantile
import Definitions.hex_3f.hex_99.Def_OAI_Probability_GaussianPropeller_QuantileCalculus
import Definitions.hex_dd.hex_04.Def_OAI_Probability_GaussianPropeller_HeatMaximum
import Definitions.hex_a7.hex_3f.Def_OAI_Probability_GaussianPropeller_SmoothedConcavity
import Definitions.hex_22.hex_d5.Def_OAI_Probability_GaussianPropeller_SoftMinimum
import Definitions.hex_8d.hex_80.Def_OAI_Probability_GaussianPropeller_ConeConcavity
import Definitions.hex_b3.hex_22.Def_OAI_Probability_GaussianPropeller_OneCell
import Definitions.hex_ee.hex_fc.Def_OAI_Probability_GaussianPropeller_Mills
import Definitions.hex_b7.hex_ac.Def_OAI_Probability_GaussianPropeller_Taylor
import Definitions.hex_34.hex_1c.Def_OAI_Probability_GaussianPropeller_ProbabilityBounds
import Definitions.hex_4a.hex_f2.Def_OAI_Probability_GaussianPropeller_Attainment
import Definitions.hex_7e.hex_a1.Def_OAI_Probability_GaussianPropeller_PairIntegral
import Definitions.hex_18.hex_d7.Def_OAI_Probability_GaussianPropeller_ResidualBounds
import Definitions.hex_16.hex_62.Def_OAI_Probability_GaussianPropeller_Polar
import Definitions.hex_e6.hex_9c.Def_OAI_Probability_GaussianPropeller_CapIntegral
import Definitions.hex_83.hex_37.Def_OAI_Probability_GaussianPropeller_Coordinates
import Definitions.hex_6c.hex_92.Def_OAI_Probability_GaussianPropeller_CapBounds

open OAI OAI.GaussianPropeller OAI.GaussianPropeller.Cap
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology BigOperators
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open Metric
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal
open Coords OneCell ProbabilityBounds Polar
open scoped Topology
variable {n : ℕ}

theorem OAI.GaussianPropeller.Cap.moment_rearrange (K : Set (CE (n+1))) (hK : MeasurableSet K)
    (hcone : ∀ r:ℝ, 0<r → ∀ x, r•x∈K ↔ x∈K) {a : ℝ} (ha : 0≤a) :
    (∫ x : CE (n+1), K.indicator (fun x=>x 0) x ∂stdGaussian (CE (n+1))) ≤
      capM n a + a/Real.sqrt (1+a^2) * (radial (n+1) (1/2)/radial n (1/2)) *
        ((stdGaussian (CE (n+1))).real K-capP n a) := by sorry
