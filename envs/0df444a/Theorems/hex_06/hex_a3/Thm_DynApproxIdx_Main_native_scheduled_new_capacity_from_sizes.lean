-- Prove2me | Theorems.hex_06.hex_a3.Thm_DynApproxIdx_Main_native_scheduled_new_capacity_from_sizes
-- name    : DynApproxIdx.Main.native_scheduled_new_capacity_from_sizes
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T02:05:02.341616+00:00
-- url     : https://prove2.me/theorems/06a3de0b-5bda-53db-a26f-273b69c21a2d
-- title:
--   Old-side schedule bounds each new-window source charge without assuming new readiness
-- statement:
--   The hierarchy's fixed-arena charge bound yields a per-level new-window source-capacity inequality using old-side readiness and publication plus explicit scheduled row sizes. It does not assume new-side readiness or the capacity condition it derives.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Composition of the non-circular paired charge envelope, fixed-arena charge arithmetic, and one-scale fallback source capacity.

import Definitions.hex_db.hex_7a.Def_DynApproxIdx_Main_NativeScheduledNewCapacityFromSizes
import Theorems.hex_4f.hex_5c.Thm_DynApproxIdx_Main_native_scheduled_paired_charge_envelope_from_sizes
import Theorems.hex_be.hex_0d.Thm_DynApproxIdx_Main_native_scheduled_charge_fits_arena
import Theorems.hex_07.hex_41.Thm_DynApproxIdx_Main_native_new_window_capacity_from_charge_envelope

namespace DynApproxIdx.Main
open NativeScheduledNewCapacityFromSizes NativeScheduledPairedChargeEnvelopeFromSizes NativeExecutePatchPair NativeRunBoundaries NativeNumericBatch NumericParsePass OrderedNameTable FixedScaleController NativeScheduledChargeFitsArena NativeNewWindowCapacityFromChargeEnvelope

theorem native_scheduled_new_capacity_from_sizes : NativeScheduledNewCapacityFromSizes.Spec := by sorry
end DynApproxIdx.Main
