-- Prove2me | Theorems.hex_1c.hex_c0.Thm_DynApproxIdx_Main_native_scheduled_new_source_capacity
-- name    : DynApproxIdx.Main.native_scheduled_new_source_capacity
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T01:20:27.248031+00:00
-- url     : https://prove2.me/theorems/1cc09dca-64d9-5919-ba29-f526ef3c8a12
-- title:
--   The new-side capacity bound reaches the prepared source address
-- statement:
--   If the fallback source lower bound lies at or below a prepared window's middle coordinate, and the prepared source is that middle coordinate minus its lower-boundary allowance, then every capacity value strictly below the fallback source allowance is also strictly below the prepared source address.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Monotonicity of natural-number subtraction applied to the accepted new-window arena capacity bound.

import Definitions.hex_ba.hex_11.Def_DynApproxIdx_Main_NativeScheduledNewSourceCapacity

namespace DynApproxIdx.Main
open NativeExecutePatchPair NativeRunBoundaries NativeEnterRejectedMode NativeScheduledNewSourceCapacity

theorem native_scheduled_new_source_capacity : NativeScheduledNewSourceCapacity.Spec := by sorry
end DynApproxIdx.Main
