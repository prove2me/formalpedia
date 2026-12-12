-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_no_letter_frame
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T06:13:06.002681+00:00
-- url     : https://prove2.me/submissions/5138f67f-6cd6-4be6-9a21-289b44205b49

import Definitions.hex_f8.hex_99.Def_DynApproxIdx_Main_NativeParseLevelsNoLetterFrame
import Theorems.hex_b7.hex_fa.Thm_DynApproxIdx_Main_native_parse_levels_frame

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeParseLevelsNoLetterFrame
open DynApproxIdx.Main.NativeParseLevelsNoLetter
open DynApproxIdx.Main.NativeParseLevelsFrame

theorem solution : NativeParseLevelsNoLetterFrame.Spec := by
  intro ops arenas D H top U rows xs dones decs names s d image high low comp
  rcases image with ⟨⟨base, family⟩, nonletter⟩
  have preserved := native_parse_levels_frame ops arenas D H top U rows xs dones decs names s d base high low comp
  exact ⟨⟨preserved, family⟩, nonletter⟩
