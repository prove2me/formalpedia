-- Prove2me | Theorems.hex_12.hex_f0.Thm_DynApproxIdx_Main_native_faithful_run_patch_output
-- name    : DynApproxIdx.Main.native_faithful_run_patch_output
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T14:41:49.507113+00:00
-- url     : https://prove2.me/theorems/12f01a69-7ca5-5d4b-9ef9-c6991b40d92b
-- title:
--   Derive faithful rows from run-pass emission
-- statement:
--   The raw run-pass emitter produces rows whose names faithfully represent compressed symbols when boundary IDs match their retained runs, the input IDs spell the edited word, and the packed output spell, width, and side-bit facts hold.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing; faithfulness of local run-compression patch emission.

import Definitions.hex_13.hex_79.Def_DynApproxIdx_Main_NativeFaithfulRunPatchOutput
import Theorems.hex_56.hex_ab.Thm_DynApproxIdx_Main_native_faithful_numeric_output
import Theorems.hex_2f.hex_a6.Thm_DynApproxIdx_Main_native_run_emission_semantics

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeFaithfulRunPatchOutput

theorem native_faithful_run_patch_output : NativeFaithfulRunPatchOutput.Spec := by sorry
end DynApproxIdx.Main
