-- Prove2me | Theorems.hex_0f.hex_6a.Thm_DynApproxIdx_Main_native_good_scheduled_plan_new_window_geometry
-- name    : DynApproxIdx.Main.native_good_scheduled_plan_new_window_geometry
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T01:57:40.838498+00:00
-- url     : https://prove2.me/theorems/0f6a76ba-a63d-5c08-8db3-6f708dc6c0f3
-- title:
--   Every scheduled edit level has a preserved, capacious new window
-- statement:
--   The levelwise row-growth bound and at-most-one-character new edit imply that every narrow patch window fits the phase-adjusted fallback bank. The new source remains readable after old publication, the old endpoint lies before the source, and the new bank has 9 words per narrow row of capacity.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Composition of the scheduled narrow-capacity bound with the concrete fallback-centered plan geometry.

import Definitions.hex_be.hex_1d.Def_DynApproxIdx_Main_NativeGoodScheduledPlanNewWindowGeometry
import Theorems.hex_82.hex_4c.Thm_DynApproxIdx_Main_native_good_plan_ready_new_window_geometry
import Theorems.hex_ed.hex_65.Thm_DynApproxIdx_Main_native_scheduled_narrow_fits_parse_scale

namespace DynApproxIdx.Main
open NativeGoodScheduledPlanNewWindowGeometry NativeGoodPlanReadyNewWindowGeometry NativeScheduledNarrowFitsParseScale NativeExecuteEditLayer NativeExecutePatchPair NativePatchWindowLoad NativeGoodFallbackPatchBankWindow NativeRunBoundaries DualPatchFringes SignatureArena NativeEnterRejectedMode FixedScaleController

theorem native_good_scheduled_plan_new_window_geometry : NativeGoodScheduledPlanNewWindowGeometry.Spec := by sorry
end DynApproxIdx.Main
