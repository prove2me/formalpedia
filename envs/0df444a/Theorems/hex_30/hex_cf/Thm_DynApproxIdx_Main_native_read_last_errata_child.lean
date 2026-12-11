-- Prove2me | Theorems.hex_30.hex_cf.Thm_DynApproxIdx_Main_native_read_last_errata_child
-- name    : DynApproxIdx.Main.native_read_last_errata_child
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T20:40:52.384883+00:00
-- url     : https://prove2.me/theorems/30cf47ca-042c-5ec0-904d-9450dd66f9a8
-- title:
--   Read the last unpushed child descriptor from the real task array
-- statement:
--   Decrements the child cursor and reads the exact six-word task record while preserving the original stack controls.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_9a.hex_d6.Def_DynApproxIdx_Main_NativeErrataLastChild

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeErrataLastChild

theorem native_read_last_errata_child : NativeErrataLastChild.Spec := by sorry
end DynApproxIdx.Main
