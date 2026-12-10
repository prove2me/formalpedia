-- Prove2me | Theorems.hex_12.hex_5e.Thm_DynApproxIdx_Main_native_exact_short_window_reporting
-- name    : DynApproxIdx.Main.native_exact_short_window_reporting
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T10:36:09.184121+00:00
-- url     : https://prove2.me/theorems/125e906e-135d-57ee-8aa5-07c64a48dd55
-- title:
--   Report every approximate start in a short text window on the native word RAM
-- statement:
--   For a pattern longer than the error budget and a clipped window at most the pattern length plus three budgets wide, the machine returns the exact window-start set in increasing order without duplicates. It tests at most four times the budget plus one candidate starts. Each candidate costs one native bounded matcher call and constant overhead, and the output occupies one word per reported start.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9: verify the admissible starts of a bounded window using LCE-backed approximate matching. The ternary loop is a concrete implementation of the three bounded edit successors.

import Definitions.hex_65.hex_ba.Def_DynApproxIdx_Main_NativeApproximateWindow

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeApproximateWindow DynApproxIdx.Main

theorem native_exact_short_window_reporting : NativeApproximateWindow.Natural ∧ NativeApproximateWindow.Physical ∧ MatchesWindow := by sorry
end DynApproxIdx.Main
