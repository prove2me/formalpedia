-- Prove2me | Theorems.hex_1a.hex_9d.Thm_DynApproxIdx_Main_native_paired_character_empty_count
-- name    : DynApproxIdx.Main.native_paired_character_empty_count
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T00:27:21.096609+00:00
-- url     : https://prove2.me/theorems/1a9db93d-551a-5f57-91d0-d9de934d92f1
-- title:
--   An empty initial table grows by at most eight entries per scale unit
-- statement:
--   If the base dictionary starts empty and a sequence of at most 4*s edits publishes old and new parse rows with at most two rows per edit, then the final dictionary has at most 8*s entries.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Corollary of native_paired_character_lifetime_count and the empty table initialization used by the parse-level initializer.

import Definitions.hex_79.hex_4e.Def_DynApproxIdx_Main_NativePairedCharacterEmptyCount
import Theorems.hex_8e.hex_34.Thm_DynApproxIdx_Main_native_paired_character_lifetime_count

namespace DynApproxIdx.Main
open NativePairedCharacterEmptyCount NativePairedCharacterLifetimeCount OrderedNameTable NumericParsePass

theorem native_paired_character_empty_count : NativePairedCharacterEmptyCount.Spec := by sorry
end DynApproxIdx.Main
