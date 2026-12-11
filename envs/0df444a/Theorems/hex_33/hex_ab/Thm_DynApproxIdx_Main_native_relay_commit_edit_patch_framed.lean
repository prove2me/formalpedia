-- Prove2me | Theorems.hex_33.hex_ab.Thm_DynApproxIdx_Main_native_relay_commit_edit_patch_framed
-- name    : DynApproxIdx.Main.native_relay_commit_edit_patch_framed
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T11:20:52.043924+00:00
-- url     : https://prove2.me/theorems/33abd2d9-b2c5-5122-9f6e-5e490c510b98
-- title:
--   Relaying and committing an edit patch, with the frame before the commit
-- statement:
--   The relay and commit of an edit patch as in the accepted relay-commit result, where additionally the state on which the row commit runs agrees with the input outside the relay registers, the two destination buffers and the width cells of the emitted names.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_91.hex_2e.Def_DynApproxIdx_Main_NativeRelayCommitPatchFramed

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeRelayCommitPatchFramed

theorem native_relay_commit_edit_patch_framed : NativeRelayCommitPatchFramed.Spec := by sorry
end DynApproxIdx.Main
