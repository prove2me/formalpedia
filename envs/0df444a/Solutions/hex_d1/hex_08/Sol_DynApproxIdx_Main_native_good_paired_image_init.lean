-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_paired_image_init
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T06:26:16.848343+00:00
-- url     : https://prove2.me/submissions/b937d906-2600-44c4-a991-3f2ee477d322

import Definitions.hex_2d.hex_0d.Def_DynApproxIdx_Main_NativeGoodPairedImageInit
import Theorems.hex_24.hex_8f.Thm_DynApproxIdx_Main_native_good_fallback_image
import Theorems.hex_e7.hex_fc.Thm_DynApproxIdx_Main_native_parse_levels_no_letter_init
import Theorems.hex_c4.hex_4a.Thm_DynApproxIdx_Main_native_parse_levels_no_letter_frame

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodPairedImageInit
open DynApproxIdx.Main.NativeGoodPairedImage
open DynApproxIdx.Main.NativeParseLevelsInit
open DynApproxIdx.Main.NativeParseLevelsNoLetterInit
open DynApproxIdx.Main.NativeParseLevelsNoLetterFrame
open DynApproxIdx.Main.NativeParseLevelsNoLetter
open DynApproxIdx.Main.NativeNumericFormation
open DynApproxIdx.Main.DirectoryParseRepair
open DynApproxIdx.Main.FixedScaleController

theorem solution : NativeGoodPairedImageInit.Spec := by
  intro w sc M X E N C b power k scale R B jobs ops z U H initialized zero modes br fit jobsFit rowFit hlevels sourceFit totalFit coins
  let decs : ℕ → ℕ → ParseSymbol := fun _ _ => .letter 0
  let names : ℕ → ParseSymbol → ℕ := fun _ _ => 0
  have fallback := (native_good_fallback_image sc M X E N C w).2 b power k scale z initialized coins
  have parse := native_parse_levels_no_letter_init b power k scale
    (FixedScaleController.observe (initConfig w [k, scale])) (FixedScaleController.observe z)
    R B jobs ops decs names initialized zero modes br fit jobsFit rowFit hlevels sourceFit totalFit
  have high : ∀ mo, highReady (minSource FixedScaleController.directory H) ((fun _ : Pass => ∅) mo) := by
    intro mo
    simp [DirectoryParseRepair.highReady]
  have parseState : ImageWithNoLetter ops (arenas R B jobs U H) FixedScaleController.directory H
      (firstSource b scale) U (rows U) (fun _ => none) (fun _ => ∅) decs names (state z.mem) :=
    native_parse_levels_no_letter_frame ops (arenas R B jobs U H) FixedScaleController.directory H
      (firstSource b scale) U (rows U) (fun _ => none) (fun _ => ∅) decs names
      (FixedScaleController.observe z) (state z.mem) parse high (by intro c hD hc; rfl)
      (by intro l hl q hq k hk; rfl)
  exact ⟨fallback, firstSource b scale, rows U, (fun _ => none), (fun _ => ∅), decs, names,
    parseState, high⟩
