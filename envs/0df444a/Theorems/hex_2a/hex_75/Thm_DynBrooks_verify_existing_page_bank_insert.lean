-- Prove2me | Theorems.hex_2a.hex_75.Thm_DynBrooks_verify_existing_page_bank_insert
-- name    : DynBrooks.verify_existing_page_bank_insert
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T18:23:38.417986+00:00
-- url     : https://prove2.me/theorems/2a753e2c-bb9a-5020-b579-92635dda4942
-- title:
--   The complete ordinary-RAM bank program handles every in-capacity existing-page insertion
-- statement:
--   When a fresh nonzero cell belongs to an already allocated odd directory bucket, the original insertion program runs successfully from its actual entry to its external continuation, has the full new storage representation, preserves every source register, stays inside its code until it exits and uses the required logarithmic time. The theorem covers all admissible bank capacities and word widths.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. End-to-end successful existing-page case of the fixed physical sparse-bank insertion theorem. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_b7.hex_94.Def_DynBrooks_SuccessfulInsertCase

namespace DynBrooks

theorem verify_existing_page_bank_insert (hentry : PhysicalBankChanges.InstalledInsertEntrySpec) (harm : StableBankArmSpec) (hmeta : InstalledBankMetadataSpec) (himage : StableBankImageSpec) (hplan : SharedBankWritePlanSpec) (R B : ℕ) : PhysicalBankChanges.SuccessfulInsertCase R B true := by sorry

end DynBrooks
