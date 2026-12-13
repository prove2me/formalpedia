-- Prove2me | solution 1 for DynApproxIdx.Main.native_paired_window_charge_envelope
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T23:14:51.220623+00:00
-- url     : https://prove2.me/submissions/f73f4d6b-84fc-4a5e-9173-04897ab88755

import Definitions.hex_4d.hex_ce.Def_DynApproxIdx_Main_NativePairedWindowChargeEnvelope
import Theorems.hex_42.hex_64.Thm_DynApproxIdx_Main_native_published_old_charge
import Theorems.hex_ce.hex_ee.Thm_DynApproxIdx_Main_native_ready_window_size

open DynApproxIdx.Main
open OrderedNameTable NumericParsePass NativeExecutePatchPair NativeRunBoundaries
open NativeNumericBatch NativePublishedOldCharge NativeReadyWindowSize NativePairedWindowChargeEnvelope

theorem solution : NativePairedWindowChargeEnvelope.Spec := by
  intro bits σ B top root H M rawOld rawNew e x y w side t L c words start root' L' g d
    hold hnew hpub hOldText hNewText hedge hM
  have eachBound (j : ℕ) (hj : j < H) :
    wordCharge (count (t j) + (x j).size (e j)) * (x j).size (e j) +
      wordCharge (count (pack (t j) ((x j).rows (e j) (side j))).2 + (y j).size (e j)) * (y j).size (e j) ≤
      wordCharge M * (rawOld + rawNew + 4*H + 4) := by
    have hjlt := hj
    have hOldReady := hold j hjlt
    have hNewReady := hnew j hjlt
    have hPublished := hpub j hjlt
    rcases hedge j hjlt with ⟨hlower, hupper⟩
    have hOldSize := native_ready_window_size σ B top root .old (e j) (x j)
      (w j) (side j) (t j) (L j) (c j) hOldReady
    have hNewSize := native_ready_window_size σ B top root .new (e j) (y j)
      (w j) (side j) (t j) (L j) (c j) hNewReady
    have hOldText' := hOldText j hjlt
    have hNewText' := hNewText j hjlt
    have hOldBound : (x j).size (e j) ≤ rawOld + 2*j + 2 := by omega
    have hNewBound : (y j).size (e j) ≤ rawNew + 2*j + 2 := by omega
    have hParameters := hM j hjlt
    have hOldN : count (t j) + (x j).size (e j) ≤ M := by omega
    have hOldLog : logBound (count (t j) + (x j).size (e j)) ≤ logBound M := by
      unfold logBound
      exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
    have hOldPow := Nat.pow_le_pow_left hOldLog 2
    have hOldCharge : wordCharge (count (t j) + (x j).size (e j)) ≤ wordCharge M := by
      unfold wordCharge
      exact Nat.mul_le_mul_left 1120 hOldPow
    have hNewCharge := native_published_old_charge σ B top root (e j) (x j) (y j)
      (w j) (side j) (t j) (L j) (c j) hOldReady (words j) (start j) (root' j)
      (L' j) (g j) (d j) hPublished
    have hNewLog : logBound (count (t j) + (x j).size (e j) + (y j).size (e j)) ≤ logBound M := by
      unfold logBound
      exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
    have hNewPow := Nat.pow_le_pow_left hNewLog 2
    have hNewBaseCharge : wordCharge (count (t j) + (x j).size (e j) + (y j).size (e j)) ≤ wordCharge M := by
      unfold wordCharge
      exact Nat.mul_le_mul_left 1120 hNewPow
    have hOldMul := Nat.mul_le_mul_right ((x j).size (e j)) hOldCharge
    have hNewMul := Nat.mul_le_mul_right ((y j).size (e j)) hNewBaseCharge
    have hWindowCharge :
        wordCharge (count (t j) + (x j).size (e j)) * (x j).size (e j) +
          wordCharge (count (pack (t j) ((x j).rows (e j) (side j))).2 + (y j).size (e j)) * (y j).size (e j) ≤
          wordCharge M * ((x j).size (e j) + (y j).size (e j)) := by
      calc
        _ ≤ wordCharge M * (x j).size (e j) +
            wordCharge M * (y j).size (e j) := Nat.add_le_add hOldMul (hNewCharge.trans hNewMul)
        _ = _ := by ring
    have hWindowSize : (x j).size (e j) + (y j).size (e j) ≤ rawOld + rawNew + 4*j + 4 := by omega
    have hLevel :
        wordCharge (count (t j) + (x j).size (e j)) * (x j).size (e j) +
          wordCharge (count (pack (t j) ((x j).rows (e j) (side j))).2 + (y j).size (e j)) * (y j).size (e j) ≤
          wordCharge M * (rawOld + rawNew + 4*H + 4) := by
      calc
        _ ≤ wordCharge M * ((x j).size (e j) + (y j).size (e j)) := hWindowCharge
        _ ≤ wordCharge M * (rawOld + rawNew + 4*j + 4) := Nat.mul_le_mul_left _ hWindowSize
        _ ≤ wordCharge M * (rawOld + rawNew + 4*H + 4) := Nat.mul_le_mul_left _ (by omega)
    exact hLevel
  calc
    Finset.sum (Finset.range H) (fun j =>
        wordCharge (count (t j) + (x j).size (e j)) * (x j).size (e j) +
        wordCharge (count (pack (t j) ((x j).rows (e j) (side j))).2 + (y j).size (e j)) * (y j).size (e j)) ≤
      Finset.sum (Finset.range H) (fun _ => wordCharge M * (rawOld + rawNew + 4*H + 4)) := by
      apply Finset.sum_le_sum
      intro j hj
      exact eachBound j (Finset.mem_range.mp hj)
    _ = wordCharge M * (H * (rawOld + rawNew + 4*H + 4)) := by simp; ring

