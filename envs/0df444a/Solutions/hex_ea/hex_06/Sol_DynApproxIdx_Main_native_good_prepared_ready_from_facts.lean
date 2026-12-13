-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_ready_from_facts
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T05:58:14.364674+00:00
-- url     : https://prove2.me/submissions/3048fb90-3a35-46b2-a4e6-8e7882db089a

import Definitions.hex_6b.hex_37.Def_DynApproxIdx_Main_NativeGoodPreparedReadyFromFacts
import Theorems.hex_58.hex_be.Thm_DynApproxIdx_Main_native_origin_ready_after_old_of_ready_after_old

open DynApproxIdx.Main
open DynBrooks TemporarySideJournal NativeParseLevelsCompilerScheduleReadyNoLetter
open NativeGoodPreparedReadyFromFacts NativeExecuteEditLayer NativeExecutePatchPair
open NativeExecutePatchPairOrigin NativePrepareEditPatchBuffers SignatureArena SignatureProvenance

theorem solution : NativeGoodPreparedReadyFromFacts.Spec := by
  intro bits σ p u z hResult hReady hFloor
  rcases hReady with ⟨hOld, hAfterOld⟩
  exact fun _ => ⟨hOld, hAfterOld,
    native_origin_ready_after_old_of_ready_after_old σ p.radix p.current.top p.root p.edges
      p.left p.right p.current.widths p.current.sides p.dictionary p.vocabulary z hAfterOld,
    hFloor⟩

