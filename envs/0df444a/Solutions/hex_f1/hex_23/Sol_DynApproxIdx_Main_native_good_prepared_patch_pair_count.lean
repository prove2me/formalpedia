-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_patch_pair_count
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T19:48:22.537228+00:00
-- url     : https://prove2.me/submissions/075f8194-7512-473c-b094-110faf49017a

import Definitions.hex_d9.hex_34.Def_DynApproxIdx_Main_NativeGoodPreparedPatchPairCount
import Theorems.hex_7a.hex_19.Thm_DynApproxIdx_Main_native_good_prepared_patch_schedule_bounds

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodPreparedPatchPairCount
open DynApproxIdx.Main.NativeGoodPreparedPatchScheduleBounds
open DynApproxIdx.Main.NativeGoodTextImage DynApproxIdx.Main.NativeParseLevelsNoLetter
open DynApproxIdx.Main.NativeGoodPairedImage DynApproxIdx.Main.NativeLetterIngress
open DynApproxIdx.Main.NativeStartEditDirectory DynApproxIdx.Main.NativeParsePatchSchedule
open DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.NativeReplacementTree
open DynApproxIdx.Main.OrderedNameTable
open DynApproxIdx.Main.FixedScaleController (PassRow)

theorem solution : DynApproxIdx.Main.NativeGoodPreparedPatchPairCount.Spec := by
  intro w sc M X E N C D H U ops arenas es ts coins m image
  intro R B top wb bo bn row rb i t L e s u d words L' prepared oldRows newRows
  obtain ⟨parseTop, rows, xs, dones, decs, names, hImage, hPatch⟩ :=
    native_good_prepared_patch_schedule_bounds w sc M X E N C D H U ops arenas es ts coins m
      image R B top wb bo bn row rb i t L e s u d words L' prepared
  refine ⟨parseTop, rows, xs, dones, decs, names, hImage, ?_⟩
  intro hRows
  let initial := NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)
  calc
    (∑ j ∈ Finset.range H, ((oldRows j).length + (newRows j).length)) ≤
        ∑ j ∈ Finset.range H,
          (initial.old.length + initial.new.length + 4*H) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjlt : j < H := Finset.mem_range.mp hj
      have schedule := hPatch.2 j (Nat.le_of_lt hjlt)
      have hOldLen := congrArg List.length (hRows j hjlt).1
      have hNewLen := congrArg List.length (hRows j hjlt).2
      have hOld : (oldRows j).length ≤ initial.old.length + 2*j := by
        have h := schedule.2.1
        have h' : (oldRows j).length =
            (NativeParsePatchSchedule.patchAt ops
              (NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs names)
              (NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)) j).old.length := by
          simpa using hOldLen
        rw [h']
        simpa [initial] using h
      have hNew : (newRows j).length ≤ initial.new.length + 2*j := by
        have h := schedule.2.2
        have h' : (newRows j).length =
            (NativeParsePatchSchedule.patchAt ops
              (NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs names)
              (NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)) j).new.length := by
          simpa using hNewLen
        rw [h']
        simpa [initial] using h
      omega
    _ = H * (initial.old.length + initial.new.length + 4*H) := by simp
