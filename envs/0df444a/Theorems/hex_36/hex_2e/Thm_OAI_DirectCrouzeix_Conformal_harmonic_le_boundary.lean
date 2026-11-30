-- Prove2me | Theorems.hex_36.hex_2e.Thm_OAI_DirectCrouzeix_Conformal_harmonic_le_boundary
-- name    : OAI.DirectCrouzeix.Conformal.harmonic_le_boundary
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T06:03:32.202979+00:00
-- url     : https://prove2.me/theorems/362e50d8-6e47-4b96-949a-bdf8d1cdf59a
-- title:
--   Weak maximum principle for harmonic functions on bounded open subsets of the plane
-- statement:
--   Let $U\subseteq\mathbb{C}$ be a bounded open set and let $u:\mathbb{C}\to\mathbb{R}$ be harmonic on $U$ (as a function of the two real variables $\operatorname{Re}z,\operatorname{Im}z$) and continuous on the closure $\overline U$. If $M\in\mathbb{R}$ bounds $u$ on the boundary, that is, $u(z)\le M$ for every $z\in\partial U$, then
--
--   $$
--   u(z)\le M\qquad\text{for all } z\in\overline U .
--   $$
--
--   This is the weak maximum principle for harmonic functions in the plane; no connectedness of $U$ is required. Applied to $u-w$ and to $w-u$, it shows that two functions harmonic on a bounded open set, continuous up to the boundary and equal on the boundary, coincide on $\overline U$; in this development that uniqueness is used to identify harmonic functions with Poisson integrals.
--
--   **Formalization Note** Harmonicity is Mathlib's `HarmonicOnNhd u U`: at every point of $U$ the function is $C^2$ on a neighbourhood and its Laplacian vanishes on a neighbourhood. Together with continuity on $\overline U$ this is the predicate `HarmonicContOnCl u U`. The boundary $\partial U$ is the topological frontier `frontier U`, which equals $\overline U\setminus U$ because $U$ is open.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/DirectCrouzeix/PoissonBoundary.lean#L167-L197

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

open OAI OAI.DirectCrouzeix OAI.DirectCrouzeix.Conformal
open scoped Matrix Matrix.Norms.L2Operator Kronecker
open MeasureTheory Set Filter Metric
open scoped Topology Interval ENNReal NNReal ComplexConjugate
open Filter Metric Set
open scoped Topology ComplexConjugate
open Function Complex
open scoped Pointwise
open InnerProductSpace Real

theorem OAI.DirectCrouzeix.Conformal.harmonic_le_boundary {U : Set ℂ} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {u : ℂ → ℝ}
    (hu : HarmonicContOnCl u U) {M : ℝ}
    (hM : ∀ z ∈ frontier U, u z ≤ M) :
    ∀ z ∈ closure U, u z ≤ M := by sorry
