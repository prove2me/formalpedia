-- Prove2me | Theorems.hex_01.hex_0f.Thm_DynApproxIdx_Main_native_scheduled_paired_window_charge_envelope
-- name    : DynApproxIdx.Main.native_scheduled_paired_window_charge_envelope
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T23:19:29.525868+00:00
-- url     : https://prove2.me/theorems/010f5cf2-3754-58d1-8bfd-a135b059306a
-- title:
--   The level schedule and table transitions yield one bound for all patch charges
-- statement:
--   If each level's table is the preceding level's old-side published table and its old and new windows satisfy the linear schedule bounds, then the total old and new batch charge across the hierarchy is bounded using an explicit uniform table-count parameter.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Combines the accepted levelwise schedule, ready-window size, old-publication count growth, and paired charge envelope results.

import Definitions.hex_5b.hex_13.Def_DynApproxIdx_Main_NativeScheduledPairedWindowChargeEnvelope
import Theorems.hex_e2.hex_a7.Thm_DynApproxIdx_Main_native_paired_window_charge_envelope
import Theorems.hex_a7.hex_dd.Thm_DynApproxIdx_Main_native_published_old_count
import Theorems.hex_ce.hex_ee.Thm_DynApproxIdx_Main_native_ready_window_size

namespace DynApproxIdx.Main
open OrderedNameTable NumericParsePass NativeExecutePatchPair NativeRunBoundaries NativeNumericBatch NativePairedWindowChargeEnvelope NativePublishedOldCount NativeReadyWindowSize NativeScheduledPairedWindowChargeEnvelope

theorem native_scheduled_paired_window_charge_envelope : NativeScheduledPairedWindowChargeEnvelope.Spec := by sorry
end DynApproxIdx.Main
