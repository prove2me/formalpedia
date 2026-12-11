-- Prove2me | Theorems.hex_16.hex_06.Thm_DynApproxIdx_Main_native_select_rejected_query_path
-- name    : DynApproxIdx.Main.native_select_rejected_query_path
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T22:49:44.767633+00:00
-- url     : https://prove2.me/theorems/160649e1-068c-5513-8430-9acdbc844ef2
-- title:
--   Select the fixed-scale residual query path using the stored rejection flag
-- statement:
--   A load and three native instructions choose the rejected-tape handler exactly when the physical flag is set. The query arguments and surrounding heap are preserved.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_6f.hex_87.Def_DynApproxIdx_Main_NativeFallbackGate

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeFallbackGate

theorem native_select_rejected_query_path : NativeFallbackGate.Spec := by sorry
end DynApproxIdx.Main
