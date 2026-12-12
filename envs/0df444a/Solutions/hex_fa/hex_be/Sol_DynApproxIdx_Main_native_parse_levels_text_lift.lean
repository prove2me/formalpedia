-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_text_lift
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T03:21:24.614746+00:00
-- url     : https://prove2.me/submissions/bc92998e-99e5-4581-9595-f75e52db9bee

import Definitions.hex_27.hex_0a.Def_DynApproxIdx_Main_NativeParseLevelsTextLift
import Theorems.hex_c4.hex_9d.Thm_DynApproxIdx_Main_native_parse_levels_layer_semantics
import Theorems.hex_52.hex_df.Thm_DynApproxIdx_Main_native_parse_levels_text_step

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeParseLevelsTextLift
open DynApproxIdx.Main.NativeParseLevelsLayerSemantics
open DynApproxIdx.Main.NativeParseLevelsSoundAdvance
open DynApproxIdx.Main.NativeEditLayerMeaning
open DynApproxIdx.Main.LocalParseSplice
open DynApproxIdx.Main.MeasuredParseEndpoints
open DynApproxIdx.Main.MeasuredSequence

theorem solution : NativeParseLevelsTextLift.Spec := by
  intro ops arenas D H top U rows xs dones decs names state j p edit before after
    himage hj hop horiginal hdecode haligned happly hbefore
  have hAlignedOrig := haligned
  rcases haligned with ⟨hsound, htree, hcut, hbeforeTokens, hafterTokens, hbeforeLen, hremove, hrows⟩
  have hsem := native_parse_levels_layer_semantics ops arenas D H top U rows xs dones decs names state
    j p edit himage hj hop horiginal hdecode hcut hbeforeTokens hafterTokens hbeforeLen hremove hrows
  have htext := native_parse_levels_text_step ops arenas D H top U rows xs dones decs names state
    j p edit before after himage hj hop horiginal hdecode hAlignedOrig happly hbefore
  exact ⟨htext, hsem.2.2 before after happly hbefore.symm⟩
