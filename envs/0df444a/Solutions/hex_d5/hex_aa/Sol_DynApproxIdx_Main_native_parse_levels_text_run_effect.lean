-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_text_run_effect
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T03:32:21.381078+00:00
-- url     : https://prove2.me/submissions/353ce071-18fa-4d4b-9837-a241a2ee44ef

import Definitions.hex_fb.hex_4f.Def_DynApproxIdx_Main_NativeParseLevelsTextRunEffect
import Theorems.hex_68.hex_0b.Thm_DynApproxIdx_Main_native_parse_levels_sound_run_effect
import Theorems.hex_fa.hex_be.Thm_DynApproxIdx_Main_native_parse_levels_text_lift

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeParseLevelsTextRunEffect
open DynApproxIdx.Main.NativeParseLevelsSoundAdvance
open DynApproxIdx.Main.NativeParseLevelsSoundRunEffect
open DynApproxIdx.Main.NativeParseLevelsRunEffect
open DynApproxIdx.Main.NativeRunEditDirectoryOrigin
open DynApproxIdx.Main.NativeEditLayerMeaning
open DynApproxIdx.Main.NativeParseLevelsTextLift
open DynApproxIdx.Main.NativeExecuteEditLayer
open DynApproxIdx.Main.NativeParseLevelsAdvance
open DynApproxIdx.Main.DirectoryParseRepair (highReady minSource)
open DynApproxIdx.Main.NativeSelectEditPass
open DynApproxIdx.Main.NativeParseInfo
open DynApproxIdx.Main.FixedScaleController (observe)
open DynApproxIdx.Main.MeasuredParseEndpoints
open DynApproxIdx.Main.MeasuredSequence

theorem solution : NativeParseLevelsTextRunEffect.Spec := by
  intro w K N p W cache c d ops arenas D H U rows xs dones decs names j hi dec name edit before after
    hImage hj hop horiginal hdecode haligned happly hbefore layout effect
  obtain ⟨scan, execution, wo, wn, words, root, so, sn, L', L'', u, v, start, beforeCommit,
      commitOut, done, hScan, hOutcome, hFrame, hImage', hHigh⟩ :=
    native_parse_levels_sound_run_effect w K N p W cache c d ops arenas D H U rows xs dones decs names
      j hi dec name hImage hj layout horiginal effect
  have hText := native_parse_levels_text_lift ops arenas D H p.current.top U rows xs dones decs names
    (TemporarySideJournal.observe c) j p edit before after hImage hj hop horiginal hdecode haligned
    happly hbefore
  have hResult : (p.update wo wn).result = p.current.result := by
    simp [Plan.update, NativeFinishEditPatch.RowUpdate.result]
  have hText' : flatten (asMeasured p (p.update wo wn).result) = after := by
    simpa [hResult] using hText.1
  exact ⟨scan, execution, wo, wn, words, root, so, sn, L', L'', u, v, start, beforeCommit,
    commitOut, done, hScan, hOutcome, hFrame, hImage', hHigh, hText'⟩
