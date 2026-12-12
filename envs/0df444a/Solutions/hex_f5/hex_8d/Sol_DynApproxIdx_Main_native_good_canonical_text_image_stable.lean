-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_canonical_text_image_stable
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T11:20:32.188922+00:00
-- url     : https://prove2.me/submissions/a184b4cf-2c52-4f3d-b395-6034445e4208

import Definitions.hex_1b.hex_49.Def_DynApproxIdx_Main_NativeGoodCanonicalTextImage
import Theorems.hex_24.hex_8f.Thm_DynApproxIdx_Main_native_good_fallback_image
import Theorems.hex_c4.hex_4a.Thm_DynApproxIdx_Main_native_parse_levels_no_letter_frame
import Theorems.hex_84.hex_b2.Thm_DynApproxIdx_Main_native_rejected_live_frame
import Theorems.hex_7b.hex_fb.Thm_DynApproxIdx_Main_native_count_cells_by_frame

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodCanonicalTextImage DynApproxIdx.Main.NativeGoodPairedImage DynApproxIdx.Main.NativeGoodFallbackImage
open DynApproxIdx.Main.NativeParseLevelsNoLetter DynApproxIdx.Main.NativeParseLevelsFrame DynApproxIdx.Main.NativeParseLevels
open DynApproxIdx.Main.NativeFallbackLedger DynApproxIdx.Main.NativeRejectedLive DynApproxIdx.Main.NativeCellCountFrame
open DynApproxIdx.Main.FixedScaleController DynApproxIdx.Main.DirectoryParseRepair DynApproxIdx.Main.MeasuredSpliceCompanion

theorem solution : NativeGoodCanonicalTextImage.StableSpec := by
  intro w sc M X E N C D H U ops arenas es ts coins a b image stable
  rcases image with ⟨paired, top, rows, xs, dones, decs, names, parsed, high, represents, aligned⟩
  rcases paired with ⟨fallback, _, _, _, _, _, _, _, _⟩
  have fbStable := (native_good_fallback_image sc M X E N C w).1
  have memAgree : ∀ j, 128 ≤ j → j ≠ FixedScaleController.header+2 → b.mem j=a.mem j := by
    intro j hj _
    exact stable.1 j hj
  have fallback' := fbStable es ts coins a.mem b.mem fallback memAgree
  rcases parsed with ⟨⟨physical, family⟩, nonletter⟩
  have parsedBase : ImageWithNoLetter ops arenas D H top U rows xs dones decs names
      (NativeGoodPairedImage.state a.mem) := ⟨⟨physical, family⟩, nonletter⟩
  have hD160 : 160 ≤ D := physical.directory
  let s : RangeTree.RAM.NatState := NativeGoodPairedImage.state a.mem
  let d : RangeTree.RAM.NatState := NativeGoodPairedImage.state b.mem
  have low : ∀ c, D ≤ c → c < top → d.mem c=s.mem c := by
    intro c hD hc
    have hc160 : 160 ≤ c := le_trans hD160 hD
    have h := stable.1 c (by omega)
    simpa [s, d, NativeGoodPairedImage.state] using congrArg BitVec.toNat h
  have hDsrc : D ≤ DirectoryParseRepair.minSource D H := by
    unfold DirectoryParseRepair.minSource
    omega
  have htopFloor : D ≤ top := le_trans hDsrc physical.sourceFloor
  have comp : ∀ l < H, ∀ q < (arenaAt ops arenas l).limit, ∀ k < 32,
      d.mem (base (arenaAt ops arenas l).C q+k)=s.mem (base (arenaAt ops arenas l).C q+k) := by
    intro l hl q hq k hk
    have lev := physical.levels l hl
    rcases lev.1 with ⟨_, lim128, limC, _⟩
    have topLimit : top ≤ (arenaAt ops arenas l).limit := lev.2.1
    have cell128 : 128 ≤ base (arenaAt ops arenas l).C q+k := by
      unfold base
      omega
    have h := stable.1 (base (arenaAt ops arenas l).C q+k) cell128
    simpa [s, d, NativeGoodPairedImage.state] using congrArg BitVec.toNat h
  have parsed' := native_parse_levels_no_letter_frame ops arenas D H top U rows xs dones decs names s d
    parsedBase high low comp
  have paired' : NativeGoodPairedImage.Image w sc M X E N C D H U ops arenas es ts coins b.mem :=
    ⟨fallback', top, rows, xs, dones, decs, names, parsed', high⟩
  refine ⟨paired', top, rows, xs, dones, decs, names, parsed', high, represents, ?_⟩
  cases aligned with
  | inl hempty => exact Or.inl hempty
  | inr hfw =>
    rcases hfw with ⟨fw, namesAligned⟩
    have descInv := fw.live.scale.2.1
    have topInv : fw.top ≤ fw.inv := by
      have room := fw.room
      unfold NativeEnterRejectedMode.width at room
      unfold NativeEnterRejectedMode.descriptor at descInv
      have hle := Nat.le_add_right fw.top
        ((N-((Function.update a.mem NativeRejectedHardQuery.flagCell 1)
          (FixedScaleController.header+2)).toNat)*E)
      omega
    let oldMem := Function.update a.mem NativeRejectedHardQuery.flagCell 1
    let newMem := Function.update b.mem NativeRejectedHardQuery.flagCell 1
    have memEq : ∀ j, 128 ≤ j → j < fw.inv+fw.U → j ≠ FixedScaleController.header+2 →
        newMem j=oldMem j := by
      intro j hj _ _
      by_cases hflag : j = NativeRejectedHardQuery.flagCell
      · simp [oldMem, newMem, Function.update, hflag]
      · simp [oldMem, newMem, Function.update, hflag, stable.1 j hj]
    let oldState : RangeTree.RAM.NatState := NativeGoodPairedImage.state oldMem
    let newState : RangeTree.RAM.NatState := NativeGoodPairedImage.state newMem
    have live' : NativeRejectedLive.Live (RangeTree.RAM.cap sc) fw.U fw.inv fw.B fw.top fw.t fw.L fw.old ts newState :=
      native_rejected_live_frame (RangeTree.RAM.cap sc) fw.U fw.inv fw.B fw.top fw.t fw.L fw.old ts
        oldState newState fw.live topInv (by
          intro j hj hupper hcount
          simpa [oldState, newState, NativeGoodPairedImage.state] using
            congrArg BitVec.toNat (memEq j hj hupper hcount))
    have cellsEq : NativeCellCountFrame.cellsIn newMem (NativeFallbackLedger.counted fw.U fw.inv M) =
        NativeCellCountFrame.cellsIn oldMem (NativeFallbackLedger.counted fw.U fw.inv M) := by
      apply native_count_cells_by_frame.2.2.1 w oldMem newMem (NativeFallbackLedger.counted fw.U fw.inv M)
      intro j hj
      have hj128 := hj.1
      by_cases hflag : j = NativeRejectedHardQuery.flagCell
      · simp [oldMem, newMem, Function.update, hflag]
      · simp [oldMem, newMem, Function.update, hflag, stable.1 j hj128]
    have countSame : (newMem (FixedScaleController.header+2)).toNat =
        (oldMem (FixedScaleController.header+2)).toNat := by
      by_cases hflag : FixedScaleController.header+2 = NativeRejectedHardQuery.flagCell
      · simp [oldMem, newMem, Function.update, hflag]
      · have h128 : 128 ≤ FixedScaleController.header+2 := by decide
        simp [oldMem, newMem, Function.update, hflag, stable.1 _ h128]
    refine Or.inr ⟨⟨fw.U, fw.inv, fw.B, fw.top, fw.t, fw.L, fw.old, live', ?_, fw.nonempty,
      ?_, fw.radix, fw.textBound, ?_, ?_, fw.growth, fw.editCost, fw.queryCost⟩, namesAligned⟩
    · rw [countSame]
      exact fw.count
    · rw [countSame]
      exact fw.remainingNames
    · rw [countSame]
      exact fw.room
    · calc
        NativeCellCountFrame.cellsIn newMem (NativeFallbackLedger.counted fw.U fw.inv M) =
            NativeCellCountFrame.cellsIn oldMem (NativeFallbackLedger.counted fw.U fw.inv M) := cellsEq
        _ ≤ (X+(oldMem (FixedScaleController.header+2)).toNat*E : ℕ∞) := fw.cells
        _ = (X+(newMem (FixedScaleController.header+2)).toNat*E : ℕ∞) := by rw [← countSame]

