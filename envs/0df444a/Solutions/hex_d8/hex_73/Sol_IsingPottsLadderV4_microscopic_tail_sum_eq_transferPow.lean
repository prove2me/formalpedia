-- Prove2me | solution 1 for IsingPottsLadderV4.microscopic_tail_sum_eq_transferPow
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:43:30.808323+00:00
-- url     : https://prove2.me/submissions/2fbaebd8-1e54-45fb-b98d-5f9640106563

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH
import Theorems.hex_cb.hex_67.Thm_IsingPottsLadderV4_listSum_flatMap
import Theorems.hex_1c.hex_5e.Thm_IsingPottsLadderV4_listSum_map
import Theorems.hex_44.hex_79.Thm_IsingPottsLadderV4_listSum_scale

open IsingPottsLadderV4

theorem solution {α : Type} (states : List α) (K : α → α → Int)
    (g : α → Int) (n : Nat) (s0 : α) :
    listSum (fun tail => g (finalSpin s0 tail) * edgeWeightProd K s0 tail) (allHistories states n) =
    transferPow states K g n s0 := by
  induction n generalizing s0 with
  | zero =>
    simp only [allHistories, listSum, finalSpin, edgeWeightProd, transferPow]
    grind
  | succ n ih =>
    simp only [allHistories, transferPow, transferStep]
    rw [listSum_flatMap]
    have hstep : ∀ s1,
        listSum (fun tail => g (finalSpin s0 tail) * edgeWeightProd K s0 tail)
          ((allHistories states n).map (fun rest => s1 :: rest)) =
        K s0 s1 * transferPow states K g n s1 := by
      intro s1
      rw [listSum_map]
      have heq : (fun rest => g (finalSpin s0 (s1 :: rest)) * edgeWeightProd K s0 (s1 :: rest)) =
          (fun rest => K s0 s1 * (g (finalSpin s1 rest) * edgeWeightProd K s1 rest)) := by
        funext rest
        simp only [finalSpin, edgeWeightProd]
        grind
      rw [heq, listSum_scale, ih s1]
    have hcongr : ∀ xs : List α,
        listSum (fun s1 => listSum (fun tail => g (finalSpin s0 tail) * edgeWeightProd K s0 tail)
          ((allHistories states n).map (fun rest => s1 :: rest))) xs =
        listSum (fun s1 => K s0 s1 * transferPow states K g n s1) xs := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x xs ihx => simp only [listSum, hstep x, ihx]
    exact hcongr states
