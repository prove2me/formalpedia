-- Prove2me | Theorems.hex_3e.hex_fc.Thm_DynApproxIdx_Main_RangeTree_report_catalog_slices
-- name    : DynApproxIdx.Main.RangeTree.report_catalog_slices
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:03:18.84021+00:00
-- url     : https://prove2.me/theorems/3efc4740-664e-547b-8732-9c37b87ff7fb
-- title:
--   Report live y-slices of canonical x-catalogs on the word RAM
-- statement:
--   For any represented live subset of $n$ planar points, a single report fragment locates a half-open interval of x-ranks for the closed x-range of a query. It visits the dyadic cover of that interval. For each identifier its output multiplicity is the number of selected catalogs containing its rank if the identifier is live and satisfies the closed y-bounds, and zero otherwise.
--
--   If the cover contains $m$ nodes and the output has length $k$, the fragment returns to the common operation entry with the same represented live set in time
--   $$T_{\rm rep}\le Q\big((m+1)\log_2(n+2)+k\big).$$
--   This holds for any other linked fragments and every coin tape at a word size at least a constant times $\lceil\log_2(\sigma+3)\rceil$, where $\sigma$ bounds the input and operation words. Prior output is excluded from $k$.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, §8.1, p. 44 (PDF p. 46), lines 1778–1787 and Fact 8.3. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf Component of the balanced two-level range-tree construction, specialized to a dyadic primary tree and threaded secondary catalogs.

import Definitions.hex_2f.hex_3b.Def_DynApproxIdx_Main_RangeTreeRAM

namespace DynApproxIdx.Main.RangeTree
open DynBrooks

theorem report_catalog_slices :
    ∃ (query : Program) (Q : ℝ) (u : ℕ), 0 ≤ Q ∧
    ∀ (build erase : Program) (pts : Points) (S : Set ℕ) (a b c d σ w : ℕ),
      S ⊆ {j | j < pts.length} →
      BoundedWords (pointWords pts) σ → BoundedWords (RROp.report a b c d).words σ →
      u * Nat.clog 2 (σ + 3) ≤ w → ∀ (ω : ℕ → BitVec w) (st : Config w),
      Ready build.length st pts S →
        let P := link build erase query
        let start := feed st (RROp.report a b c d).words
        ∃ (lo hi : ℕ) (st' : Config w), hi ≤ pts.length ∧
          (∀ i < pts.length,
            (lo ≤ (xOrder pts).idxOf i ∧ (xOrder pts).idxOf i < hi) ↔
              (a ≤ (point pts i).1 ∧ (point pts i).1 ≤ b)) ∧
          complete P ω start = some st' ∧ Ready build.length st' pts S ∧
          let nodes := cover (height pts.length + 1) 0 lo hi
          let out := st'.output.drop st.output.length
          (∀ i, out.count i = catalogHits pts S nodes c d i) ∧
          LeReal (time P ω start) (Q * (((nodes.length : ℝ) + 1) * L pts + out.length)) := by sorry

end DynApproxIdx.Main.RangeTree
