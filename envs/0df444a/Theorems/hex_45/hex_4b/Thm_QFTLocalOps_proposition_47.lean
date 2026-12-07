-- Prove2me | Theorems.hex_45.hex_4b.Thm_QFTLocalOps_proposition_47
-- name    : QFTLocalOps.proposition_47
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:44.19018+00:00
-- url     : https://prove2.me/theorems/454bb663-714d-553f-a6d9-ca9a88e133ee
-- title:
--   Proposition 47 — $D^+(R)$ of a region is a region
-- statement:
--   In a globally hyperbolic spacetime, if $R$ is a region (nonempty, open, causally convex, finitely many components) then so is its future Cauchy development $D^+(R)$.
--
--   Differences from the source:
--   - encoding: a time-oriented, oriented, smooth, paracompact, nonempty manifold with finitely many components, metric of signature (+,−,…,−), globally hyperbolic (no closed timelike curves, compact causal hulls of compacts) → `Spacetime E M`: Hausdorff manifold modelled on a finite-dimensional real inner product space `E`, the published `WallGSL.LorentzianMetric` (signature (−,+,…,+), time orientation by a continuous timelike vector field, causal relations by piecewise C¹ causal curves) plus these conditions; reason: the published Lorentzian-metric definition uses the opposite sign convention; g ↦ −g identifies the two classes of spacetimes
-- source:
--   J. Mandrysch, R. Simmons, M. Navascués, Causality and realizability of local operations in quantum field theory, arXiv:2607.12976v2, p. 47, Proposition 47

import Mathlib
import Definitions.hex_aa.hex_ae.Def_WallGSL_Spacetime
import Definitions.hex_59.hex_d1.Def_QFTLocalOps_Spacetime

open scoped Manifold Topology ContDiff
open Set Filter

namespace QFTLocalOps

/-- arXiv:2607.12976v2, Proposition 47, p. 47. In a globally hyperbolic spacetime, the future
Cauchy development `D⁺(R)` of a region `R` is a region. -/
theorem proposition_47 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] (st : Spacetime E M) (R : Set M) (hR : st.IsRegion R) :
    st.IsRegion (st.Dp R) := by sorry

end QFTLocalOps
