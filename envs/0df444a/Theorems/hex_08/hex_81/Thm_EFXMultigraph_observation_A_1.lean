-- Prove2me | Theorems.hex_08.hex_81.Thm_EFXMultigraph_observation_A_1
-- name    : EFXMultigraph.observation_A_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:53:29.46602+00:00
-- url     : https://prove2.me/theorems/088129da-1574-5c76-bd5b-aeee48ff31b5
-- title:
--   Observation A.1 — the PR algorithm does not decrease the minimum bundle value
-- statement:
--   Observation A.1 (arXiv:2606.18665v1, p. 29). If the PR algorithm with input $Y=(Y_1,\dots,Y_k)$ and monotone valuation $v$ returns $Y'=(Y'_1,\dots,Y'_k)$, then $\min_jv(Y_j)\le\min_jv(Y'_j)$.
--
--   Differences from the source:
--   - reading: the PR algorithm takes as input "a set of bundles" → the input bundles are pairwise disjoint (hypothesis); reason: the bundles of PR are parts of a partition of goods (Appendix A); every call in the paper (Algorithm 5) is on a partition of E_{i,j}
--   - reading: the procedure's tie-breaking is unspecified (argmax / argmin / which good is moved) → the procedure is a transition relation and the conclusion holds for every resolution of the ties; reason: the source's arguments do not depend on how ties are broken
-- source:
--   arXiv:2606.18665v1, Observation A.1, p. 29 (PDF 29)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Observation A.1 (arXiv:2606.18665v1, p. 29). If the PR algorithm with input
`Y = (Y_1, …, Y_k)` (disjoint bundles) and monotone valuation `v` returns `Y'`, then
`min(v(Y_1), …, v(Y_k)) ≤ min(v(Y'_1), …, v(Y'_k))`. -/
theorem observation_A_1 {m k : ℕ} (v : Finset (Fin m) → ℝ) (hnn : IsNonnegValuation v)
    (hmono : IsMonotoneValuation v) (Y Y' : Fin k → Finset (Fin m))
    (hdisj : Pairwise fun a b => Disjoint (Y a) (Y b)) (hk : (Finset.univ : Finset (Fin k)).Nonempty)
    (hY : PROutput v Y Y') :
    Finset.univ.inf' hk (fun j => v (Y j)) ≤ Finset.univ.inf' hk (fun j => v (Y' j)) := by sorry

end EFXMultigraph
