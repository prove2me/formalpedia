-- Prove2me | Theorems.hex_22.hex_43.Thm_DynBrooks_stable_bank_write_image
-- name    : DynBrooks.stable_bank_write_image
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T17:31:14.617842+00:00
-- url     : https://prove2.me/theorems/22434548-ae3d-5e6c-9abc-4dc00741220b
-- title:
--   A stable-page bank write reconstructs the complete arena from its two data changes and ancestor caches
-- statement:
--   For every width and in-range field, changing a key in an existing bucket modifies its one payload lane, its one unsigned-minimum lane and the selected bank’s replacement cache. All unrelated data, header, sentinel and cache words are unchanged. If the bucket remains live, these exact physical word effects together with the counters and directory reconstruct the entire sparse-bank storage invariant.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Concrete end-state calculation for the existing-page insertion and surviving-page erasure code paths. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_4a.hex_03.Def_DynBrooks_StableBankImage

namespace DynBrooks

theorem stable_bank_write_image (hplan : SharedBankWritePlanSpec) : StableBankImageSpec := by sorry

end DynBrooks
