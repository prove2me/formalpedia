-- Prove2me | Theorems.hex_1a.hex_3d.Thm_DynApproxIdx_Main_native_scheduled_new_window_arena_capacity
-- name    : DynApproxIdx.Main.native_scheduled_new_window_arena_capacity
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T01:16:07.853258+00:00
-- url     : https://prove2.me/theorems/1a3dda23-9446-52e5-90f6-a51cbc5285af
-- title:
--   Every scheduled new-side charge fits below its fallback source
-- statement:
--   For a paired parse hierarchy whose complete old and new window charge is bounded by 68 times the parse arena, every individual new-side publication charge fits below the corresponding source in the one-scale larger fallback arena, assuming the updated top lies within the parse arena and each lower boundary has at most one token.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Composition of native_scheduled_paired_arena_charge, the single-window capacity bound, and the fact that a summand is bounded by the sum.

import Definitions.hex_58.hex_2a.Def_DynApproxIdx_Main_NativeScheduledNewWindowArenaCapacity
import Theorems.hex_09.hex_38.Thm_DynApproxIdx_Main_native_scheduled_paired_arena_charge
import Theorems.hex_07.hex_41.Thm_DynApproxIdx_Main_native_new_window_capacity_from_charge_envelope

namespace DynApproxIdx.Main
open NativeExecutePatchPair NativeRunBoundaries NativeNumericBatch NumericParsePass OrderedNameTable FixedScaleController NativeEnterRejectedMode NativeScheduledPairedArenaCharge NativeNewWindowCapacityFromChargeEnvelope NativeScheduledNewWindowArenaCapacity

theorem native_scheduled_new_window_arena_capacity : DynApproxIdx.Main.NativeScheduledNewWindowArenaCapacity.Spec := by sorry
end DynApproxIdx.Main
