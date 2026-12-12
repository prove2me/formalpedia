-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_patch_row_count_total
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T19:43:42.021255+00:00
-- url     : https://prove2.me/submissions/2c7ebac9-7eff-4b36-a539-2daf20f584aa

import Definitions.hex_0e.hex_b1.Def_DynApproxIdx_Main_NativeGoodPreparedPatchRowCountTotal
import Theorems.hex_27.hex_57.Thm_DynApproxIdx_Main_native_good_prepared_patch_row_count

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodPreparedPatchRowCount
open DynApproxIdx.Main.NativeGoodPreparedPatchRowCountTotal
open DynApproxIdx.Main.NativeGoodTextImage DynApproxIdx.Main.NativeParseLevelsNoLetter
open DynApproxIdx.Main.NativeGoodPairedImage DynApproxIdx.Main.NativeLetterIngress
open DynApproxIdx.Main.NativeStartEditDirectory DynApproxIdx.Main.NativeParsePatchSchedule
open DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.NativeReplacementTree
open DynApproxIdx.Main.OrderedNameTable
open DynApproxIdx.Main.FixedScaleController (PassRow)

theorem solution : DynApproxIdx.Main.NativeGoodPreparedPatchRowCountTotal.Spec := by
  intro w sc M X E N C D H U ops arenas es ts coins m image
  intro R B top wb bo bn row rb i t L e s u d words L' prepared rs
  obtain ⟨parseTop, rows, xs, dones, decs, names, hImage, hCount⟩ :=
    native_good_prepared_patch_row_count w sc M X E N C D H U ops arenas es ts coins m
      image R B top wb bo bn row rb i t L e s u d words L' prepared
  refine ⟨parseTop, rows, xs, dones, decs, names, hImage, ?_⟩
  intro hReal
  let initial := NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)
  calc
    (∑ j ∈ Finset.range H, (rs j).length) ≤
        ∑ j ∈ Finset.range H, (initial.new.length + 2*H) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjlt : j < H := Finset.mem_range.mp hj
      have hrow := hCount j hjlt (rs j) (by simpa [initial] using hReal j hjlt)
      have hrow' : (rs j).length ≤
          (NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)).new.length + 2*j := by
        simpa [initial] using hrow
      have hrow'' : (rs j).length ≤ initial.new.length + 2*j := by
        simpa [initial] using hrow'
      omega
    _ = H * (initial.new.length + 2*H) := by simp
