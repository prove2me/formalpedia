-- Prove2me | Theorems.hex_41.hex_40.Thm_DynBrooks_relocate_packed_page
-- name    : DynBrooks.relocate_packed_page
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T14:56:01.252311+00:00
-- url     : https://prove2.me/theorems/4140f67b-1421-5594-af35-4e10d00d0bb1
-- title:
--   A word-RAM block moves and erases a packed page and repairs its directory
-- statement:
--   A packed physical word-RAM page consists of $m$ consecutive even data cells. To fill a vacancy, an unrolled block copies the final page into the vacancy, zeroes the old page, installs the moved page's new displacement in its odd directory cell and clears the retired page's odd directory cell. If the vacancy is the final page, the overlapping range is cleared, including the case of identical directory addresses. The result holds for every linked occurrence of the block, every full-width data value, and both orders of disjoint ranges. Its running time and a bound on the peak number of nonzero words from initial space $S$ are $$t=5m+2,\qquad S_{\rm peak}\le S+5m+2.$$ The source and destination cursors each advance $2m$ cells, and the proof specifies the exact contents at every address outside the three writable temporary registers. All input, output and coin state survive every instruction prefix. Only the page-owned lanes are moved, so independent packed heap lanes remain accessible.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Original RAM primitive for compact relocation in the single-memory implementation. The fixed number of lanes per page depends only on the finite program.

import Definitions.hex_28.hex_8b.Def_DynBrooks_RelocatePage

namespace DynBrooks

theorem relocate_packed_page : RelocatePageSpec := by sorry

end DynBrooks
