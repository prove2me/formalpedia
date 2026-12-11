-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_compiler_plan_bank_ready
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T19:41:29.590453+00:00
-- url     : https://prove2.me/submissions/0e1eb291-0d77-4c39-bb27-c8b319360ef8

import Definitions.hex_9f.hex_4b.Def_DynApproxIdx_Main_NativeParseLevelsCompilerPlanBankReady
import Theorems.hex_0c.hex_20.Thm_DynApproxIdx_Main_native_parse_levels_compiler_input
import Theorems.hex_7a.hex_3d.Thm_DynApproxIdx_Main_native_parse_levels_plan_bank_ready
import Theorems.hex_26.hex_5a.Thm_DynApproxIdx_Main_native_edit_layer_bankframe_parent_ready

namespace DynApproxIdx.Main
open FixedScaleController TemporarySideJournal DirectoryParseRepair NativeParseLevels
open NativeParseLevelsSoundAdvance NativeParseLevelsCompilerInput NativeParseLevelsPlanSeed
open NativeParseLevelsPlanBankReady NativeParseLevelsCompilerPlanBankReady
open NativeEditDirectoryStep NativeExecuteEditLayer NativeFinishEditPatch NativeNumericFormation
open NativeAdvanceEditPatchHeader DualPatchFringes NativePrepareEditPatchBuffers NativeExecutePatchPair
open NativeEditLayerBankFrameParentReady DynBrooks RangeTree.RAM NativeMeasuredSplice MeasuredParseEndpoints

theorem solution_impl : NativeParseLevelsCompilerPlanBankReady.Spec := by
  intro w σ ops arenas D H top U rows xs dones decs names j op a q bitBase row x i n width side rs old c
    radix root bank decode name oldMiddle newMiddle before after beforeTokens afterTokens dictionary vocabulary edit
    image hj hop ha hrow hx hold hdecode hcontrol hhigh hjobs hbit hcompiled hcut hbeforeTokens hafterTokens
    hbeforeLen hn hrows hR hbank hw h2j h2H hcursor hmode hbankWidth hpatch u plan
    hfringe hdegree hword hwidth hprepared
  have hinput : DirectoryParseRepair.Input (NativeParseInfo.kind op) a j H D top U q row x i n width side rs old
      (TemporarySideJournal.observe c) :=
    native_parse_levels_compiler_input ops arenas D H top U rows xs dones decs names
      (TemporarySideJournal.observe c) j op a row x q bitBase i n width side rs old image hj hop ha hrow hx hold
      hcontrol hhigh hjobs hbit hcompiled
  obtain ⟨p, hp, haligned, hguard, hbankReady⟩ :=
    native_parse_levels_plan_bank_ready σ ops arenas D H top U rows xs dones decs names j op a q row x i n
      width side rs old c radix root bank decode name oldMiddle newMiddle before after beforeTokens afterTokens
      dictionary vocabulary edit image hinput hj hop ha hrow hx hold hdecode hcut hbeforeTokens hafterTokens
      hbeforeLen hn hrows hR hbank hw h2j h2H hcursor hmode hbankWidth hpatch
  subst p
  have hparent := native_edit_layer_bankframe_parent_ready σ plan c u image.1.directory
    hhigh hfringe hdegree hword hwidth hprepared
  exact ⟨plan, rfl, haligned, hguard, hbankReady, hparent⟩

end DynApproxIdx.Main

theorem solution : DynApproxIdx.Main.NativeParseLevelsCompilerPlanBankReady.Spec := by
  exact DynApproxIdx.Main.solution_impl
