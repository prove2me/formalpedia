-- Prove2me | Theorems.hex_26.hex_91.Thm_DynApproxIdx_Main_native_prepared_patch_window_inputs
-- name    : DynApproxIdx.Main.native_prepared_patch_window_inputs
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T21:34:19.636484+00:00
-- url     : https://prove2.me/theorems/2691a162-6b14-5d67-9d8b-1e7f7cf0ff01
-- title:
--   Dual-fringe preparation supplies both physical patch-window inputs
-- statement:
--   After the dual-fringe routine prepares the old and new windows, its recorded source spans provide the exact word arrays required by the patch-window loader. Given the remaining arena, dictionary, and address-layout conditions, both loader inputs follow.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9 and Appendices A–B

import Definitions.hex_69.hex_e5.Def_DynApproxIdx_Main_NativePreparedPatchWindowInputs

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativePreparedPatchWindowInputs

theorem native_prepared_patch_window_inputs : NativePreparedPatchWindowInputs.Spec := by sorry
end DynApproxIdx.Main
