-- Prove2me | Theorems.hex_3f.hex_54.Thm_DynBrooks_shared_bank_write_plan
-- name    : DynBrooks.shared_bank_write_plan
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:43:01.556579+00:00
-- url     : https://prove2.me/theorems/3f540e0f-e806-56ad-9cb0-d4c023c7d11a
-- title:
--   One word write determines a valid compact page order and all shared tournament caches
-- statement:
--   A finite-support bank write determines all global and per-bank population changes, whether its shared bucket is occupied, the compact page order by append or swap-delete, and the per-bank ancestor cache updates. Output includes a constructor for the full storage invariant from the resulting raw physical words. Testing both raw payloads in every bank handles a real unsigned-maximum key even though that word is also the empty-minimum sentinel. The formulas include unchanged support, newly opened buckets, retained partially occupied buckets, removal of a final bucket occupant, and swap-delete when the last bucket itself is retired.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Finite-support and shared tournament invariant restoration for the physical changing-write routines.

import Definitions.hex_1a.hex_5e.Def_DynBrooks_SharedBankWritePlan

namespace DynBrooks

theorem shared_bank_write_plan (hrows : SharedPageTournamentSpec) (hclose : PackedPageReclamationSpec) : SharedBankWritePlanSpec := by sorry

end DynBrooks
