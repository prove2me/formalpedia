-- Prove2me | solution 1 for AutobidInapprox.existence_M_one
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:21:56.234325+00:00
-- url     : https://prove2.me/submissions/d1ce68a5-4c64-4efd-ab57-bc64e69ab38c

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model

open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N] [DecidableEq N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (hM : I.M = 1)
    (w : S → N) (hw : ∀ j i, I.val i j ≤ I.val (w j) j) :
    I.IsEquilibrium (fun _ => 1) (fun i j => if i = w j then 1 else 0) := by
  have heff : ∀ i j, I.effReserve i j = 0 := by
    intro i j; simp [Instance.effReserve, hNR.1 j, hNR.2 i j]
  have hbid : ∀ i j, I.bid (fun _ => 1) i j = I.val i j := by
    intro i j; simp [Instance.bid]
  have hprice : ∀ j, I.price (fun _ => 1) (w j) j ≤ I.val (w j) j := by
    intro j
    unfold Instance.price
    rw [heff, max_le_iff]
    refine ⟨hV.1 _ _, ?_⟩
    unfold Instance.highestOther
    rw [Finset.fold_max_le]
    exact ⟨hV.1 _ _, fun i' _ => by rw [hbid]; exact hw j i'⟩
  refine ⟨fun _ => ⟨le_rfl, hM.ge⟩, fun i j => ?_, fun i j hx => ?_, fun j => ?_, fun i => ?_,
    fun i hi => absurd hM.symm hi⟩
  · simp only; split_ifs <;> norm_num
  · have hi : i = w j := by by_contra h; simp [h] at hx
    subst hi
    exact ⟨fun i' => by rw [hbid, hbid]; exact hw j i', by rw [heff, hbid]; exact hV.1 _ _⟩
  · have hs : ∑ i, (if i = w j then (1 : ℝ) else 0) = 1 := by simp
    exact ⟨hs.le, fun h => absurd h (by rw [hs]; exact lt_irrefl 1)⟩
  · refine Finset.sum_le_sum fun j _ => ?_
    simp only; split_ifs with h
    · subst h; simpa using hprice j
    · simp
