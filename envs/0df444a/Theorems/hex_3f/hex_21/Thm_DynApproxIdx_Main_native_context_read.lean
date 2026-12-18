-- Prove2me | Theorems.hex_3f.hex_21.Thm_DynApproxIdx_Main_native_context_read
-- name    : DynApproxIdx.Main.native_context_read
-- status  : Proved
-- author  : @pcharalampo
-- created : 2026-12-18T08:44:46.84222+00:00
-- url     : https://prove2.me/theorems/3f218bdb-f59c-5bfe-99ed-db5a10e1ccd1
-- title:
--   Native prefix and suffix descent
-- statement:
--   The native context reader folds selected subtrees from either end with the specified bounds and frame, costing at most 48 times one plus tree height, plus one step.
-- source:
--   Native command correctness for Dynamic Approximate Text Indexing.

import Definitions.hex_73.hex_7c.Def_DynApproxIdx_Main_NativeContextRead

theorem DynApproxIdx.Main.native_context_read : DynApproxIdx.Main.NativeContextRead.NativeContextReadSpec := by sorry
