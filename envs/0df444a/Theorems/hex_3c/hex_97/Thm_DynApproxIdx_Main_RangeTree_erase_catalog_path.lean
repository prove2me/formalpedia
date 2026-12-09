-- Prove2me | Theorems.hex_3c.hex_97.Thm_DynApproxIdx_Main_RangeTree_erase_catalog_path
-- name    : DynApproxIdx.Main.RangeTree.erase_catalog_path
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:03:23.439638+00:00
-- url     : https://prove2.me/theorems/3c973564-f6e4-521c-8097-8cb3e8091fa5
-- title:
--   Delete a live identifier along its range-tree search path
-- statement:
--   For any represented subset of the original $n$ identifiers, a single deletion fragment handles a request to delete a live identifier $i$. It returns to the common read instruction representing exactly the former live set with $i$ removed. Its time, including dispatch and return, satisfies
--   $$T_{\rm del}\le D\log_2^2(n+2).$$
--   The bound is uniform over the other linked fragments, prior output, and coin tape, for widths at least a constant times $\lceil\log_2(\sigma+3)\rceil$ when $\sigma$ bounds the input and operation words. This is the single-operation contract for updating the secondary catalogs on the primary search path.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, §8.1, p. 44 (PDF p. 46), lines 1778–1787 and Fact 8.3. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf Component of the balanced two-level range-tree construction, specialized to a dyadic primary tree and threaded secondary catalogs.

import Definitions.hex_2f.hex_3b.Def_DynApproxIdx_Main_RangeTreeRAM

namespace DynApproxIdx.Main.RangeTree
open DynBrooks

theorem erase_catalog_path :
    ∃ (erase : Program) (D : ℝ) (u : ℕ), 0 ≤ D ∧
    ∀ (build query : Program) (pts : Points) (S : Set ℕ) (i σ w : ℕ),
      S ⊆ {j | j < pts.length} → i ∈ S →
      BoundedWords (pointWords pts) σ → BoundedWords (RROp.del i).words σ →
      u * Nat.clog 2 (σ + 3) ≤ w → ∀ (ω : ℕ → BitVec w) (st : Config w),
      Ready build.length st pts S →
        let P := link build erase query
        let start := feed st (RROp.del i).words
        LeReal (time P ω start) (D * L pts ^ 2) ∧
        ∃ st', complete P ω start = some st' ∧ Ready build.length st' pts ((RROp.del i).apply S) := by sorry

end DynApproxIdx.Main.RangeTree
