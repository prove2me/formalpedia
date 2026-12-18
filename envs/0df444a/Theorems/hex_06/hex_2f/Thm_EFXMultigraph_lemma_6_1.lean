-- Prove2me | Theorems.hex_06.hex_2f.Thm_EFXMultigraph_lemma_6_1
-- name    : EFXMultigraph.lemma_6_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:00:11.221487+00:00
-- url     : https://prove2.me/theorems/062f77f0-7efb-5bdf-8f29-93eb7ab8d908
-- title:
--   Lemma 6.1 — the two strict main-case-A inequalities yield a complete EFX allocation in polynomial time
-- statement:
--   Lemma 6.1 (arXiv:2606.18665v1, p. 16). If $X$ is height-one and for distinct agents $k,i,\ell,j$ we have $k\to i$, $\ell\to j$, $D_j(X)\cup a_{j,k}\succ_jX_j$ and $D_i(X)\cup a_{i,\ell}\succ_iX_i$, then we can construct a complete EFX allocation in polynomial time.
--
--   Differences from the source:
--   - reading: "we can construct ... in polynomial time" with no machine model fixed (valuation comparisons treated as elementary, pp. 7, 11, 34) → PolyTimeFrom / PolyTimeEFXFrom: one value-oracle program, fixed before the instance, receiving the multigraph, the unit-bundle tables and the allocation, reads valuations only through value queries v_i(S) and makes at most p(n+m) queries for a fixed polynomial p; bookkeeping between queries is not counted; reason: the source gives no bit encoding of real-valued cancelable valuations; a unit-cost value oracle is the model its algorithms use (each comparison is two queries)
-- source:
--   arXiv:2606.18665v1, Lemma 6.1, p. 16 (PDF 16)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma 6.1 (arXiv:2606.18665v1, p. 16). If `X` is height-one and for some distinct agents
`k, i, ℓ, j` we have `k → i`, `ℓ → j`, `D_j(X) ∪ a_{j,k} ≻_j X_j` and `D_i(X) ∪ a_{i,ℓ} ≻_i X_i`, then
we can construct a complete EFX allocation in polynomial time. -/
theorem lemma_6_1 :
    PolyTimeEFXFrom fun n m I U X =>
      IsHeightOne U X ∧ ∃ k i l j : Fin n, [k, i, l, j].Nodup ∧ Resents U X k i ∧ Resents U X l j ∧
        I.v j (X j) < I.v j (Dset U X j ∪ U.a j k) ∧ I.v i (X i) < I.v i (Dset U X i ∪ U.a i l) := by sorry

end EFXMultigraph
