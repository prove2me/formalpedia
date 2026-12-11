-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_layer_semantics
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T16:23:19.677694+00:00
-- url     : https://prove2.me/submissions/65421dd1-8e20-4452-9b70-34448daaf562

import Definitions.hex_b6.hex_8a.Def_DynApproxIdx_Main_NativeParseLevelsLayerSemantics
import Theorems.hex_37.hex_11.Thm_DynApproxIdx_Main_native_parse_levels_aligned_plan
import Theorems.hex_22.hex_98.Thm_DynApproxIdx_Main_native_identify_measured_edit_layer

theorem solution : DynApproxIdx.Main.NativeParseLevelsLayerSemantics.Spec := by
  intro ops arenas D H top U rows xs dones decs names s j p edit image hj hop horiginal hdecode
    hcut hold hnew hbefore hremove hrows
  have aligned := DynApproxIdx.Main.native_parse_levels_aligned_plan ops arenas D H top U rows xs dones decs names s j p edit
    image hj hop horiginal hdecode hcut hold hnew hbefore hremove hrows
  exact DynApproxIdx.Main.native_identify_measured_edit_layer p edit aligned
