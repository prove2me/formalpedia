-- Prove2me | solution 1 for DynApproxIdx.Main.native_persistent_lce
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T08:52:49.907096+00:00
-- url     : https://prove2.me/submissions/3dd00b7f-47e4-4cbe-850f-c46232500e41

import Definitions.hex_ad.hex_c7.Def_DynApproxIdx_Main_NativePersistentLCE
import Theorems.hex_3f.hex_21.Thm_DynApproxIdx_Main_native_context_read
import Theorems.hex_d7.hex_50.Thm_DynApproxIdx_Main_semantic_context
import Theorems.hex_b8.hex_f3.Thm_DynApproxIdx_Main_native_endpoint
import Theorems.hex_17.hex_da.Thm_DynApproxIdx_Main_fragment_alignment
import Theorems.hex_2f.hex_05.Thm_DynApproxIdx_Main_native_fragment_splitter
import Theorems.hex_c5.hex_eb.Thm_DynApproxIdx_Main_native_literal_loop
import Theorems.hex_d0.hex_eb.Thm_DynApproxIdx_Main_native_persistent_search
import Theorems.hex_96.hex_54.Thm_DynApproxIdx_Main_native_persistent_lce_link

open DynApproxIdx.Main
theorem solution : NativePersistentLCE.Natural ∧ NativePersistentLCE.Physical := by
  have split := native_fragment_splitter (native_endpoint (semantic_context native_context_read)) fragment_alignment
  exact ⟨native_persistent_search (native_literal_loop split),native_persistent_lce_link split⟩
