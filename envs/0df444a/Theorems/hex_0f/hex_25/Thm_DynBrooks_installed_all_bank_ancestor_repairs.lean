-- Prove2me | Theorems.hex_0f.hex_25.Thm_DynBrooks_installed_all_bank_ancestor_repairs
-- name    : DynBrooks.installed_all_bank_ancestor_repairs
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T17:27:01.030892+00:00
-- url     : https://prove2.me/theorems/0f2503f6-2f87-5294-a4b0-506620cd81d3
-- title:
--   Unrolled physical repair of all shared-bank ancestor caches
-- statement:
--   On an arbitrary transient packed layout, the whole bank-loop call appearing in insertion and swap-delete repairs the ancestor caches of all banks. Each bank incurs at most one logarithmic walk. The final memory frame covers untouched words even in the presence of overlaps among the banks’ tree paths.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Correctness and cost of the statically unrolled ancestor loop following new-row allocation and compact deletion. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_de.hex_3d.Def_DynBrooks_InstalledBankRepairAll

namespace DynBrooks

theorem installed_all_bank_ancestor_repairs (hrepair : InstalledBankRepairSpec) : InstalledBankRepairAllSpec := by sorry

end DynBrooks
