-- Prove2me | Theorems.hex_05.hex_ae.Thm_DynApproxIdx_Main_native_edit_origin_schedule_of_plans
-- name    : DynApproxIdx.Main.native_edit_origin_schedule_of_plans
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T20:01:03.781405+00:00
-- url     : https://prove2.me/theorems/05aecf57-ea7c-57a2-a976-2131cd95c8eb
-- title:
--   An invariant over remaining plans yields the provenance-preserving edit schedule
-- statement:
--   If an invariant indexed by the remaining edit plans gives the guard and final acceptance at the top, and a ready, aligned head plan whose every provenance-carrying layer effect re-establishes the invariant below it, then the origin-carrying edit schedule holds over the corresponding layers with the same summed charges and allowances.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_1f.hex_5d.Def_DynApproxIdx_Main_NativeEditOriginScheduleOfPlans

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeEditOriginScheduleOfPlans

theorem native_edit_origin_schedule_of_plans : DynApproxIdx.Main.NativeEditOriginScheduleOfPlans.Spec := by sorry
end DynApproxIdx.Main
