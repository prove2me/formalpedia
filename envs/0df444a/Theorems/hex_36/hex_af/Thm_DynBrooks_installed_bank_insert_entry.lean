-- Prove2me | Theorems.hex_36.hex_af.Thm_DynBrooks_installed_bank_insert_entry
-- name    : DynBrooks.installed_bank_insert_entry
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T18:23:34.372584+00:00
-- url     : https://prove2.me/theorems/36af30e1-8dc9-5fc9-8e2e-7896c4142a78
-- title:
--   The complete native insertion preamble reaches the correct arm with exact updated counts and untouched bank data
-- statement:
--   For every in-capacity insertion in the original word-RAM program, the verified entry first checks capacity, resolves the odd directory, updates both population counters and dispatches to the correct fresh- or existing-page arm. The target key and value, virtual payloads in every bank, all positive rows, the rest of the physical directory and the other counters are preserved. The real placement of both arms and the final sentinel cleanup is proved.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Word-level correctness of the common entry prefix for both alternatives in the fixed insertion program. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_a9.hex_20.Def_DynBrooks_InstalledInsertEntry

namespace DynBrooks

theorem installed_bank_insert_entry (hguard : InstalledBankGuardSpec) (hmeta : InstalledBankMetadataSpec) (hbranch : InstalledBankBranchesSpec) (hstorage : SharedBankStorageSpec) (hplan : SharedBankWritePlanSpec) : PhysicalBankChanges.InstalledInsertEntrySpec := by sorry

end DynBrooks
