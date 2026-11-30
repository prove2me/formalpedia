-- Prove2me | Theorems.hex_01.hex_61.Thm_OAI_DirectCrouzeix_Geometry_convex_quadratic_range
-- name    : OAI.DirectCrouzeix.Geometry.convex_quadratic_range
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T06:38:50.340225+00:00
-- url     : https://prove2.me/theorems/0161f2eb-3529-419a-b8af-c2689fb0f92d
-- title:
--   Toeplitz–Hausdorff theorem: the numerical range of a linear operator is convex
-- statement:
--   Let $\mathcal{E}$ be a complex inner product space whose inner product $\langle x,y\rangle$ is conjugate-linear in $x$ and linear in $y$; neither completeness nor finite dimension is assumed. Let $T:\mathcal{E}\to\mathcal{E}$ be a $\mathbb{C}$-linear map, not necessarily bounded. The numerical range of $T$ is
--
--   $$
--   W(T)=\bigl\{\langle x,Tx\rangle:\ x\in\mathcal{E},\ \|x\|=1\bigr\}\subseteq\mathbb{C}.
--   $$
--
--   **Theorem (Toeplitz–Hausdorff).** $W(T)$ is a convex subset of $\mathbb{C}$, viewed as a real vector space: for all $z,w\in W(T)$ and all real $r,s\ge0$ with $r+s=1$,
--
--   $$
--   r\,z+s\,w\in W(T).
--   $$
--
--   If $\mathcal{E}=\{0\}$ the set $W(T)$ is empty, and the statement holds trivially. Convexity of the numerical range is a basic structural fact in matrix and operator theory. Applied to $n\times n$ complex matrices acting on $\mathbb{C}^n$, it shows that the numerical range of a matrix is a compact convex set, which is what allows it to be approximated from outside by smooth convex domains.
--
--   **Formalization Note** The space is a type `E` with `[NormedAddCommGroup E] [InnerProductSpace ℂ E]`, the operator is `T : E →ₗ[ℂ] E`, the values are `inner ℂ x (T x)` (Mathlib's inner product is conjugate-linear in the first argument), and convexity is `Convex ℝ` of the set of these values over unit vectors.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/DirectCrouzeix/Convexity.lean#L201-L244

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
import Definitions.hex_81.hex_d1.Def_OAI_Analysis_DirectCrouzeix_InverseExterior
import Definitions.hex_e8.hex_14.Def_OAI_Analysis_DirectCrouzeix_SupportNets
import Definitions.hex_6a.hex_52.Def_OAI_Analysis_DirectCrouzeix_Convexity

open OAI OAI.DirectCrouzeix OAI.DirectCrouzeix.Geometry
universe u_140 u_141 u_142
open scoped Matrix Matrix.Norms.L2Operator Kronecker
open MeasureTheory Set Filter Metric
open scoped Topology Interval ENNReal NNReal ComplexConjugate
open Filter Metric Set
open scoped Topology ComplexConjugate
open Set Filter Metric
open scoped Topology ComplexConjugate
open Set Filter Metric
open scoped Topology ComplexConjugate
open Set Filter Metric
open scoped Topology ComplexConjugate
open Set Filter Metric
open scoped Topology ComplexConjugate
open Set Filter Metric
open scoped Topology ComplexConjugate
open Set
open scoped ComplexConjugate Matrix
variable {E : Type u_142} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem OAI.DirectCrouzeix.Geometry.convex_quadratic_range (T : E →ₗ[ℂ] E) :
    Convex ℝ {z : ℂ | ∃ x : E, ‖x‖ = 1 ∧ inner ℂ x (T x) = z} := by sorry
