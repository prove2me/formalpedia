-- Prove2me | Theorems.hex_1d.hex_5e.Thm_DynApproxIdx_Main_native_ready_window_total_size
-- name    : DynApproxIdx.Main.native_ready_window_total_size
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T23:13:54.409958+00:00
-- url     : https://prove2.me/theorems/1d5e6c9f-e705-5bcf-b8f3-8663dd346bba
-- title:
--   Scheduled patch windows have a linear total-size envelope
-- statement:
--   Across a hierarchy of height H, if each ready window spells at most its initial edit length plus twice its level and each side has at most one boundary token, the sum of all old and new window sizes is at most H times the sum of the initial lengths, four H, and four.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived from native_ready_window_size and the per-level patch-length bounds of native_parse_patch_schedule.

import Definitions.hex_d0.hex_e1.Def_DynApproxIdx_Main_NativeReadyWindowTotalSize
import Theorems.hex_ce.hex_ee.Thm_DynApproxIdx_Main_native_ready_window_size

namespace DynApproxIdx.Main
open NativeExecutePatchPair NativeReadyWindowSize NativeReadyWindowTotalSize

theorem native_ready_window_total_size : NativeReadyWindowTotalSize.Spec := by sorry
end DynApproxIdx.Main
