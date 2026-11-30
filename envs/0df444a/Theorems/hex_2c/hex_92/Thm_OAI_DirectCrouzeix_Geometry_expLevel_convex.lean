-- Prove2me | Theorems.hex_2c.hex_92.Thm_OAI_DirectCrouzeix_Geometry_expLevel_convex
-- name    : OAI.DirectCrouzeix.Geometry.expLevel_convex
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T06:24:58.944855+00:00
-- url     : https://prove2.me/theorems/2c92be8a-c05a-4758-a790-d261767fdfaa
-- title:
--   Convexity of a sum of exponentials of real-affine functions on $\mathbb{C}$
-- statement:
--   Let $\iota$ be a finite index set, and let $v_i\in\mathbb{C}$ and $b_i\in\mathbb{R}$ for $i\in\iota$. Regard $\mathbb{C}$ as the real plane with the inner product $\langle u,z\rangle=\operatorname{Re}(\overline{u}\,z)=\operatorname{Re}u\,\operatorname{Re}z+\operatorname{Im}u\,\operatorname{Im}z$, and let
--   $$
--   L(z)=\sum_{i\in\iota}e^{\langle v_i,z\rangle+b_i}\qquad(z\in\mathbb{C}).
--   $$
--   Then $L$ is a convex function on all of $\mathbb{C}$, viewed as a real vector space: for all $x,y\in\mathbb{C}$ and all real $\alpha,\beta\ge0$ with $\alpha+\beta=1$,
--
--   $$
--   L(\alpha x+\beta y)\le\alpha L(x)+\beta L(y).
--   $$
--
--   Consequently the sublevel sets $\{L<1\}$ and $\{L\le1\}$ are convex. In the surrounding development such sublevel sets serve as smooth convex outer approximations of compact convex sets, in particular of the numerical range of a matrix, and convexity of $L$ is also used to show that the domains to which the Riemann mapping theorem is applied, obtained from the exterior $\{L>1\}$ by an inversion, are simply connected.
--
--   **Formalization Note** $L$ is `expLevel v b` with `v : ι → ℂ`, `b : ι → ℝ` and `[Fintype ι]`, and $\langle\cdot,\cdot\rangle$ is `inner ℝ` on $\mathbb{C}$. The statement is `ConvexOn ℝ univ (expLevel v b)`, which also records that the domain $\mathbb{C}$ is convex.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/DirectCrouzeix/ExponentialLevels.lean#L77-L89

import Mathlib
import Definitions.hex_10.hex_69.Def_DirectCrouzeix
import Definitions.hex_52.hex_ec.Def_OAI_Analysis_DirectCrouzeix_PositiveBlocks
import Definitions.hex_b9.hex_37.Def_OAI_Analysis_DirectCrouzeix_Resolvent
import Definitions.hex_1a.hex_62.Def_OAI_Analysis_DirectCrouzeix_PolynomialCalculus
import Definitions.hex_b8.hex_03.Def_OAI_Analysis_DirectCrouzeix_HilbertSchmidt
import Definitions.hex_3e.hex_43.Def_OAI_Analysis_DirectCrouzeix_SingularPairs
import Definitions.hex_29.hex_32.Def_OAI_Analysis_DirectCrouzeix_Sharpness
import Definitions.hex_70.hex_77.Def_OAI_Analysis_DirectCrouzeix_CircleFourier
import Definitions.hex_0f.hex_15.Def_OAI_Analysis_DirectCrouzeix_BoundaryEnergy
import Definitions.hex_d8.hex_d4.Def_OAI_Analysis_DirectCrouzeix_PolynomialEnergy
import Definitions.hex_3c.hex_a5.Def_OAI_Analysis_DirectCrouzeix_CompactIntegrals
import Definitions.hex_bf.hex_61.Def_OAI_Analysis_DirectCrouzeix_DividedDifferences
import Definitions.hex_2d.hex_d7.Def_OAI_Analysis_DirectCrouzeix_TaylorFourier
import Definitions.hex_4d.hex_1c.Def_OAI_Analysis_DirectCrouzeix_FaberPolynomials
import Definitions.hex_94.hex_ff.Def_OAI_Analysis_DirectCrouzeix_BoundaryKernel
import Definitions.hex_ba.hex_9a.Def_OAI_Analysis_DirectCrouzeix_KernelContraction
import Definitions.hex_91.hex_ee.Def_OAI_Analysis_DirectCrouzeix_FaberEnergy
import Definitions.hex_b9.hex_39.Def_OAI_Analysis_DirectCrouzeix_FaberCalculus
import Definitions.hex_11.hex_a7.Def_OAI_Analysis_DirectCrouzeix_NormalFamilies
import Definitions.hex_4d.hex_22.Def_OAI_Analysis_DirectCrouzeix_ExtremalEmbedding
import Definitions.hex_04.hex_1b.Def_OAI_Analysis_DirectCrouzeix_DiskMapping
import Definitions.hex_3a.hex_9d.Def_OAI_Analysis_DirectCrouzeix_PoissonBoundary
import Definitions.hex_a6.hex_2d.Def_OAI_Analysis_DirectCrouzeix_HarmonicReflection
import Definitions.hex_c7.hex_28.Def_OAI_Analysis_DirectCrouzeix_HolomorphicReflection
import Definitions.hex_eb.hex_a8.Def_OAI_Analysis_DirectCrouzeix_ConformalCollar
import Definitions.hex_8a.hex_fb.Def_OAI_Analysis_DirectCrouzeix_AnalyticCharts
import Definitions.hex_3a.hex_e2.Def_OAI_Analysis_DirectCrouzeix_ExponentialLevels

open OAI OAI.DirectCrouzeix OAI.DirectCrouzeix.Geometry
universe u_135 u_136 u_137
open scoped Matrix Matrix.Norms.L2Operator Kronecker
open MeasureTheory Set Filter Metric
open scoped Topology Interval ENNReal NNReal ComplexConjugate
open Filter Metric Set
open scoped Topology ComplexConjugate
open Set Filter Metric
open scoped Topology ComplexConjugate
open Set Filter Metric
open scoped Topology ComplexConjugate
variable {ι : Type u_135} [Fintype ι]

theorem OAI.DirectCrouzeix.Geometry.expLevel_convex (v : ι → ℂ) (b : ι → ℝ) : ConvexOn ℝ univ (expLevel v b) := by sorry
