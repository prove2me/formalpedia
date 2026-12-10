-- Prove2me | solution 2 for StrassenSpectrumObstruction.mat_rank_directSum_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:44:59.594274+00:00
-- url     : https://prove2.me/submissions/20062e61-dc55-4790-92d1-bef3734acf9f

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP
import Theorems.hex_a5.hex_78.Thm_StrassenSpectrumObstruction_ringSum_add_split
import Theorems.hex_c4.hex_28.Thm_StrassenSpectrumObstruction_ringSum_ext
import Theorems.hex_95.hex_a8.Thm_StrassenSpectrumObstruction_ringSum_zero

open StrassenSpectrumObstruction

theorem solution {K : Type} (R : CommRingOps K) {m1 n1 m2 n2 r1 r2 : Nat}
    (A : Mat K m1 n1) (B : Mat K m2 n2)
    (hA : HasRankLe R A r1) (hB : HasRankLe R B r2) :
    HasRankLe R (matDirectSum R A B) (r1 + r2) := by
  obtain ⟨UA, VA, hUV_A⟩ := hA
  obtain ⟨UB, VB, hUV_B⟩ := hB
  let U : Mat K (m1 + m2) (r1 + r2) := matDirectSum R UA UB
  let V : Mat K (r1 + r2) (n1 + n2) := matDirectSum R VA VB
  refine ⟨U, V, fun i j => ?_⟩
  unfold matMul
  rw [ringSum_add_split R r1 r2]
  if hi : i.val < m1 then
    if hj : j.val < n1 then
      have hleft : ringSum R r1 (fun t : Fin r1 =>
          R.mul (U i ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right _ _)⟩)
                (V ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right _ _)⟩ j)) =
          matMul R UA VA ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
        unfold matMul; apply ringSum_ext R r1; intro t; simp [U, V, matDirectSum, hi, hj, t.isLt]
      have hright : ringSum R r2 (fun t : Fin r2 =>
          R.mul (U i ⟨r1 + t.val, Nat.add_lt_add_left t.isLt r1⟩)
                (V ⟨r1 + t.val, Nat.add_lt_add_left t.isLt r1⟩ j)) = R.zero := by
        rw [ringSum_ext R r2 _ (fun _ => R.zero) (fun t => by
          have hnot : ¬(r1 + t.val < r1) := by omega
          simp [U, V, matDirectSum, hi, hj, hnot, R.zero_mul])]
        exact ringSum_zero R r2
      rw [hleft, hright, R.add_comm _ R.zero, R.zero_add]
      simp [matDirectSum, hi, hj, hUV_A]
    else
      have hleft : ringSum R r1 (fun t : Fin r1 =>
          R.mul (U i ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right _ _)⟩)
                (V ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right _ _)⟩ j)) = R.zero := by
        rw [ringSum_ext R r1 _ (fun _ => R.zero) (fun t => by
          simp [U, V, matDirectSum, hi, hj, t.isLt, R.mul_comm _ R.zero, R.zero_mul])]
        exact ringSum_zero R r1
      have hright : ringSum R r2 (fun t : Fin r2 =>
          R.mul (U i ⟨r1 + t.val, Nat.add_lt_add_left t.isLt r1⟩)
                (V ⟨r1 + t.val, Nat.add_lt_add_left t.isLt r1⟩ j)) = R.zero := by
        rw [ringSum_ext R r2 _ (fun _ => R.zero) (fun t => by
          have hnot : ¬(r1 + t.val < r1) := by omega
          simp [U, V, matDirectSum, hi, hj, hnot, R.zero_mul])]
        exact ringSum_zero R r2
      rw [hleft, hright, R.zero_add]
      simp [matDirectSum, hi, hj]
  else
    if hj : j.val < n1 then
      have hleft : ringSum R r1 (fun t : Fin r1 =>
          R.mul (U i ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right _ _)⟩)
                (V ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right _ _)⟩ j)) = R.zero := by
        rw [ringSum_ext R r1 _ (fun _ => R.zero) (fun t => by simp [U, V, matDirectSum, hi, hj, t.isLt, R.zero_mul])]
        exact ringSum_zero R r1
      have hright : ringSum R r2 (fun t : Fin r2 =>
          R.mul (U i ⟨r1 + t.val, Nat.add_lt_add_left t.isLt r1⟩)
                (V ⟨r1 + t.val, Nat.add_lt_add_left t.isLt r1⟩ j)) = R.zero := by
        rw [ringSum_ext R r2 _ (fun _ => R.zero) (fun t => by
          have hnot : ¬(r1 + t.val < r1) := by omega
          simp [U, V, matDirectSum, hi, hj, hnot, R.mul_comm _ R.zero, R.zero_mul])]
        exact ringSum_zero R r2
      rw [hleft, hright, R.zero_add]
      simp [matDirectSum, hi, hj]
    else
      have hleft : ringSum R r1 (fun t : Fin r1 =>
          R.mul (U i ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right _ _)⟩)
                (V ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right _ _)⟩ j)) = R.zero := by
        rw [ringSum_ext R r1 _ (fun _ => R.zero) (fun t => by simp [U, V, matDirectSum, hi, hj, t.isLt, R.zero_mul])]
        exact ringSum_zero R r1
      have hright : ringSum R r2 (fun t : Fin r2 =>
          R.mul (U i ⟨r1 + t.val, Nat.add_lt_add_left t.isLt r1⟩)
                (V ⟨r1 + t.val, Nat.add_lt_add_left t.isLt r1⟩ j)) =
          matMul R UB VB ⟨i.val - m1, by omega⟩ ⟨j.val - n1, by omega⟩ := by
        unfold matMul
        apply ringSum_ext R r2; intro t
        have hnot : ¬(r1 + t.val < r1) := by omega
        simp [U, V, matDirectSum, hi, hj, hnot, Nat.add_sub_cancel_left]
      rw [hleft, hright, R.zero_add]
      simp [matDirectSum, hi, hj, hUV_B]
