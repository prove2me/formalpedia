-- Prove2me | Theorems.hex_1d.hex_4f.Thm_DynBrooks_refresh_raw_bank_page_minimum
-- name    : DynBrooks.refresh_raw_bank_page_minimum
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:28:01.247915+00:00
-- url     : https://prove2.me/theorems/1d4f426c-a0a9-5e8c-9611-da33e2a92adf
-- title:
--   Refresh a per-bank page minimum in 17 raw word-RAM instructions
-- statement:
--   A finite 17-instruction branch-free routine recalculates the raw local minimum of a bank from its two current page payloads. Register 6 supplies the full-width key and register 8 the bank displacement. The physical result, its exact stored word, preserved cells and execution prefixes are specified, including after a payload update before subtree repair. Unsigned occupancy flags determine whether to choose the even key, the odd key, or the largest unsigned word. This handles both payloads present, either one missing, and both absent. All input, output and coin fields are preserved at every tick and the support grows by at most six physical words.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Finite full-width local representative maintenance for population-changing bank writes.

import Definitions.hex_fe.hex_34.Def_DynBrooks_RawBankPageMinimum

namespace DynBrooks

theorem refresh_raw_bank_page_minimum : RawBankPageMinimumSpec := by sorry

end DynBrooks
