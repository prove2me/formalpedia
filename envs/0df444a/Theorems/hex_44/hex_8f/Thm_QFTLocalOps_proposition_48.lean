-- Prove2me | Theorems.hex_44.hex_8f.Thm_QFTLocalOps_proposition_48
-- name    : QFTLocalOps.proposition_48
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:43.682544+00:00
-- url     : https://prove2.me/theorems/448fc51f-ae8a-50c1-b036-236cc00b8560
-- title:
--   Proposition 48 — replacing $R_+\subset D(R_-)$ by an intermediate region
-- statement:
--   Let $O$ be a compact subset of a globally hyperbolic spacetime and $R_\pm\subset O^\pm$ regions with $R_+\subset D(R_-)$. Then there is a region $T_+\subset O^+$ with $T_+\subset D^+(R_-)$ and $R_+\subset D(T_+)$.
--
--   Differences from the source:
--   - encoding: a time-oriented, oriented, smooth, paracompact, nonempty manifold with finitely many components, metric of signature (+,−,…,−), globally hyperbolic (no closed timelike curves, compact causal hulls of compacts) → `Spacetime E M`: Hausdorff manifold modelled on a finite-dimensional real inner product space `E`, the published `WallGSL.LorentzianMetric` (signature (−,+,…,+), time orientation by a continuous timelike vector field, causal relations by piecewise C¹ causal curves) plus these conditions; reason: the published Lorentzian-metric definition uses the opposite sign convention; g ↦ −g identifies the two classes of spacetimes
-- source:
--   J. Mandrysch, R. Simmons, M. Navascués, Causality and realizability of local operations in quantum field theory, arXiv:2607.12976v2, p. 47, Proposition 48

import Mathlib
import Definitions.hex_aa.hex_ae.Def_WallGSL_Spacetime
import Definitions.hex_59.hex_d1.Def_QFTLocalOps_Spacetime

open scoped Manifold Topology ContDiff
open Set Filter

namespace QFTLocalOps

/-- arXiv:2607.12976v2, Proposition 48, p. 47. Let `O` be a compact subset of a globally
hyperbolic spacetime and `R_± ⊂ O^±` regions with `R₊ ⊂ D(R₋)`. Then there is a region
`T₊ ⊂ O⁺` with `T₊ ⊂ D⁺(R₋)` and `R₊ ⊂ D(T₊)`. -/
theorem proposition_48 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] (st : Spacetime E M) (O : Set M) (hO : IsCompact O)
    (Rp Rm : Set M) (hRp : st.IsRegion Rp) (hRm : st.IsRegion Rm) (hRpO : Rp ⊆ st.outR O)
    (hRmO : Rm ⊆ st.inR O) (hD : Rp ⊆ st.D Rm) :
    ∃ Tp : Set M, st.IsRegion Tp ∧ Tp ⊆ st.outR O ∧ Tp ⊆ st.Dp Rm ∧ Rp ⊆ st.D Tp := by sorry

end QFTLocalOps
