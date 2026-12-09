-- Prove2me | Theorems.hex_23.hex_21.Thm_DynBrooks_packed_directory_store
-- name    : DynBrooks.packed_directory_store
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:05:23.436333+00:00
-- url     : https://prove2.me/theorems/232108fc-8941-52a0-bf64-3e84279ceb9f
-- title:
--   An eight-instruction RAM store updates one virtual bank field with no aliases
-- statement:
--   A family of sparse memory banks is represented by odd directory addresses and an even packed arena with $B$ bank lanes and stride at least $4B$. Given a full-width key whose bucket has an allocated page, the linked physical store block implements precisely the associated update of the finite-support bank map. The new value may be zero, and every other key of every bank reads as before. The first seven instructions preserve all old payload views, and the final pointer still identifies the addressed field. The operation has $$t=8,\qquad S_{\rm peak}\le S+4.$$ Every prefix preserves input, output and the coin cursor. Only the three fixed temporary registers and the addressed field may change. The directory hypothesis supplies page displacements for every key, including missing keys, and thus rules out accidental writes through the zero page.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Original RAM realization of updating a virtual bank entry with arbitrary full-width keys.

import Definitions.hex_bc.hex_82.Def_DynBrooks_PackedPut

namespace DynBrooks

theorem packed_directory_store : PackedPutSpec := by sorry

end DynBrooks
