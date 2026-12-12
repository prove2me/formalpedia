-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_paired_text_image_init
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T08:21:33.54609+00:00
-- url     : https://prove2.me/submissions/b9b8bc84-5634-49cb-b08f-b12ddb07ae66

import Definitions.hex_7f.hex_13.Def_DynApproxIdx_Main_NativeGoodPairedTextImageInit
import Theorems.hex_24.hex_8f.Thm_DynApproxIdx_Main_native_good_fallback_image
import Theorems.hex_e7.hex_fc.Thm_DynApproxIdx_Main_native_parse_levels_no_letter_init
import Theorems.hex_c4.hex_4a.Thm_DynApproxIdx_Main_native_parse_levels_no_letter_frame

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodPairedTextImageInit DynApproxIdx.Main.NativeGoodPairedImage DynApproxIdx.Main.NativeParseLevelsInit
open DynApproxIdx.Main.NativeParseLevelsNoLetterInit DynApproxIdx.Main.NativeParseLevelsNoLetterFrame DynApproxIdx.Main.NativeParseLevelsNoLetter
open DynApproxIdx.Main.NativeParseLevelsTextInit DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.DirectoryParseRepair DynApproxIdx.Main.FixedScaleController

theorem solution : DynApproxIdx.Main.NativeGoodPairedTextImageInit.Spec := by
  intro w sc M X E N C b power k scale R B jobs ops z U H initialized zero modes br fit jobsFit rowFit hlevels sourceFit totalFit coins
  let decs : ℕ → ℕ → ParseSymbol := fun _ _ => .letter 0
  let names : ℕ → ParseSymbol → ℕ := fun _ _ => 0
  have fallback := (native_good_fallback_image sc M X E N C w).2 b power k scale z initialized coins
  have parse := native_parse_levels_no_letter_init b power k scale
    (observe (initConfig w [k, scale])) (observe z) R B jobs ops decs names initialized zero modes br fit jobsFit rowFit hlevels sourceFit totalFit
  have high : ∀ mo, highReady (minSource directory H) ((fun _ : Pass => ∅) mo) := by
    intro mo
    simp [highReady]
  have parseState : ImageWithNoLetter ops (arenas R B jobs U H) directory H
      (firstSource b scale) U (rows U) (fun _ => none) (fun _ => ∅) decs names (state z.mem) :=
    native_parse_levels_no_letter_frame ops (arenas R B jobs U H) directory H
      (firstSource b scale) U (rows U) (fun _ => none) (fun _ => ∅) decs names
      (observe z) (state z.mem) parse high (by intro c hD hc; rfl)
      (by intro l hl q hq k hk; rfl)
  have text : ∀ j, emptyTextAt ops j = [] := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
        cases hOp : ops j <;>
          simp [emptyTextAt, FragmentPass.apply, hOp, ih, runLevel, halfLevel, parseRuns]
  refine ⟨?_, ?_⟩
  · exact ⟨fallback, firstSource b scale, rows U, (fun _ => none), (fun _ => ∅), decs, names, parseState, high⟩
  · refine ⟨rows U, (fun _ => ∅), decs, names, rfl, rfl, rfl, parseState, high, ?_⟩
    intro j hj
    rw [text j]
    simp [NativeEditFringes.sequence, DualPatchFringes.form]

