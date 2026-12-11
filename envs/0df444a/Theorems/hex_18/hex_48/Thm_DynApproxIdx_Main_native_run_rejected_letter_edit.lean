-- Prove2me | Theorems.hex_18.hex_48.Thm_DynApproxIdx_Main_native_run_rejected_letter_edit
-- name    : DynApproxIdx.Main.native_run_rejected_letter_edit
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T23:01:03.168205+00:00
-- url     : https://prove2.me/theorems/1848726c-0d7a-56b3-a029-6225e204b23f
-- title:
--   Edit the live raw text and refresh the exact query frame after rejection
-- statement:
--   A rejected-run letter edit updates the physical raw sequence, dictionary and name planes while preserving the rejection flag and installing the new live root for subsequent exact queries.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_e9.hex_4d.Def_DynApproxIdx_Main_NativeRunRejectedEdit

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeRunRejectedEdit

theorem native_run_rejected_letter_edit : NativeRunRejectedEdit.Spec := by sorry
end DynApproxIdx.Main
