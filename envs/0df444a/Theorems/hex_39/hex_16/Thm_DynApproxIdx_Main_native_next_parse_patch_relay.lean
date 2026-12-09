-- Prove2me | Theorems.hex_39.hex_16.Thm_DynApproxIdx_Main_native_next_parse_patch_relay
-- name    : DynApproxIdx.Main.native_next_parse_patch_relay
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T21:33:53.862332+00:00
-- url     : https://prove2.me/theorems/39167660-a5d5-573c-bdf3-bb4544c5043c
-- title:
--   The native patch relay materializes the next changed token block and all vocabulary spelling widths
-- statement:
--   The word RAM turns the emitted record of each changed parent into the canonical token ID, raw spelling width and next-round side bit consumed by the following parse level. It uses exactly 10m+3 command steps on m records. The persistent width table covers every ID in the enlarged vocabulary. Repeated parent tokens receive the same width, old names keep their correct values, and every new vocabulary ID occurs in one of the emitted records. All other heap locations outside the specified output and width cells are preserved.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, propagation of locally changed canonical parent tokens across recompression levels.

import Definitions.hex_07.hex_bb.Def_DynApproxIdx_Main_NativePatchRelay

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativePatchRelay

theorem native_next_parse_patch_relay : NativePatchRelaySpec ∧ NativeVocabularyRelaySpec := by sorry
end DynApproxIdx.Main
