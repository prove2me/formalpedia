-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_sound_advance
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T15:46:23.115912+00:00
-- url     : https://prove2.me/submissions/3b099d7c-15a4-4b35-b39e-c4fb6516c1ca

import Definitions.hex_c2.hex_bd.Def_DynApproxIdx_Main_NativeParseLevelsSoundAdvance
import Theorems.hex_df.hex_82.Thm_DynApproxIdx_Main_native_parse_levels_advance
import Theorems.hex_54.hex_a4.Thm_DynApproxIdx_Main_native_parse_levels_sound

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeParseLevelsSoundAdvance
open DynApproxIdx.Main.NativeParseLevelsAdvance
open DynApproxIdx.Main.NativeParseLevelsSound
open DynApproxIdx.Main.NativeParseLevels
open DynApproxIdx.Main.NativeParseLevelsKeep (Separated)
open DynApproxIdx.Main.NativeExecuteEditLayer
open DynApproxIdx.Main.DirectoryParseRepair (highReady minSource)
open DynApproxIdx.Main.MeasuredSequence (Sound)

theorem solution : NativeParseLevelsSoundAdvance.Spec := by
  intro ops arenas D H top U rows xs dones decs names s d j words p done dec name
    hImage hj hSep hHigh hCursor hOriginal hOutput hFaith
  rcases hImage with ⟨hParse, hSound⟩
  have hAdvance := native_parse_levels_advance ops arenas D H top U rows xs dones decs names
    s d j words p.current.result done dec name hParse hj hSep hHigh hCursor hOutput hFaith
  have hSound' := native_parse_levels_sound H xs j p hSound hj hOriginal
  exact ⟨⟨hAdvance.1, hSound'⟩, hAdvance.2⟩
