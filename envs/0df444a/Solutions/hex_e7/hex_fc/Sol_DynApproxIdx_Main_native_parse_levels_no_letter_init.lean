-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_no_letter_init
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T21:52:19.582407+00:00
-- url     : https://prove2.me/submissions/80e838f6-fe66-44ca-a55e-a3de8cd97d52

import Definitions.hex_4e.hex_12.Def_DynApproxIdx_Main_NativeParseLevelsNoLetterInit
import Theorems.hex_3f.hex_aa.Thm_DynApproxIdx_Main_native_parse_levels_sound_init

open DynApproxIdx.Main
open FixedScaleController DirectoryParseRepair NativeNumericFormation RangeTree.RAM
open NativeParseLevels NativeParseLevelsInit NativeParseLevelsNoLetter NativeParseLevelsNoLetterInit
open NativeParseLevelsSoundAdvance NativeParseLevelsSoundInit

theorem solution : NativeParseLevelsNoLetterInit.Spec := by
  intro b power k s before after R B jobs ops decs names U H hinit hzero hmode hBR hU hjobs hjR hHR hsource halloc
  have himage := native_parse_levels_sound_init b power k s before after R B jobs ops decs names
    hinit hzero hmode hBR hU hjobs hjR hHR hsource halloc
  refine ⟨himage, ?_⟩
  intro j hj
  simp [NativeEditLayerNoLetter.NoLetter, MeasuredSequence.flatten]
