-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_compiler_schedule_ready_no_letter
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T22:17:51.752821+00:00
-- url     : https://prove2.me/submissions/3ea0182b-5a3b-4c4b-91d6-c615ed6ce766

import Definitions.hex_02.hex_be.Def_DynApproxIdx_Main_NativeParseLevelsCompilerScheduleReadyNoLetter
import Theorems.hex_0a.hex_b9.Thm_DynApproxIdx_Main_native_parse_levels_compiler_schedule_ready

open DynApproxIdx.Main
open DynBrooks TemporarySideJournal FixedScaleController DirectoryParseRepair NativeParseLevels
open NativeParseLevelsNoLetter NativeEditLayerNoLetter OrderedNameTable NativeCompanionReplay
  NativeParseLevelsCompilerInputNoLetter NativeParseLevelsCompilerScheduleReadyNoLetter
open NativeEditDirectoryStep NativeExecuteEditLayer NativeExecuteEditLayerOrigin NativeEditDirectoryStepOrigin
open NativeParseLevelsCompilerPlanOriginReady NativeEditLayerOriginReadyStable NativeFinishEditPatch
open NativeNumericFormation NativeAdvanceEditPatchHeader DualPatchFringes NativePrepareEditPatchBuffers
open NativeExecutePatchPair NativeExecutePatchPairOrigin NativePermanentSideArguments NativeLazyParseSide
open RangeTree.RAM NativeMeasuredSplice MeasuredParseEndpoints

theorem solution : NativeParseLevelsCompilerScheduleReadyNoLetter.Spec := by
  intro w σ N base W cache ω ops arenas D H top U rows xs dones decs names j op a q bitBase row x i n
    width side rs old c radix root bank decode name oldMiddle newMiddle before after beforeTokens afterTokens
    dictionary vocabulary edit u image hj hop ha hrow hx hold hdecode hcontrol hhigh hjobs hbit hphysical
    hcut hbeforeTokens hafterTokens hbeforeLen hn hrows hR hbank hw h2j h2H hcursor hmode hbankWidth
    hpatch plan hfringe hhalf hdegree hword hprepared hfinish hframe
  have hsource : NativeEditLayerNoLetter.NoLetter x := by
    rw [hx]
    exact image.2 j hj
  have hcompiled := hphysical.toCompiled hsource
  exact native_parse_levels_compiler_schedule_ready σ N base W cache ω ops arenas D H top U rows xs dones decs names
    j op a q bitBase row x i n width side rs old c radix root bank decode name oldMiddle newMiddle before after
    beforeTokens afterTokens dictionary vocabulary edit u image.1 hj hop ha hrow hx hold hdecode hcontrol hhigh hjobs
    hbit hcompiled hcut hbeforeTokens hafterTokens hbeforeLen hn hrows hR hbank hw h2j h2H hcursor hmode
    hbankWidth hpatch hfringe hhalf hdegree hword hprepared hfinish hframe
