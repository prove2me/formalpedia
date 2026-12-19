-- Prove2me | solution 1 for AutobidInapprox.existence_single_item
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:24:07.155272+00:00
-- url     : https://prove2.me/submissions/f439216f-4490-46cb-8756-b5cb3561d224

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model

open AutobidInapprox

theorem solution {N : Type} [Fintype N] [DecidableEq N]
    (I : Instance N (Fin 1)) (hV : I.Valid) (hNR : I.NoReserve) (w : N)
    (hw : ∀ i, I.val i 0 ≤ I.val w 0) :
    I.IsEquilibrium (fun i => if i = w then I.M else 1) (fun i _ => if i = w then 1 else 0) := by
  classical
  obtain ⟨hval0, hM1, _, _⟩ := hV
  obtain ⟨hres, hsig⟩ := hNR
  set m : N → ℝ := fun i => if i = w then I.M else 1 with hmdef
  set x : N → Fin 1 → ℝ := fun i _ => if i = w then 1 else 0 with hxdef
  have hj : ∀ j : Fin 1, j = 0 := fun j => Subsingleton.elim j 0
  have heff : ∀ i j, I.effReserve i j = 0 := fun i j => by
    simp [Instance.effReserve, hres j, hsig i j]
  have hm_le : ∀ i, m i ≤ I.M := fun i => by
    simp only [hmdef]; split_ifs <;> linarith
  have hm_ge : ∀ i, 1 ≤ m i := fun i => by
    simp only [hmdef]; split_ifs <;> linarith
  have hbid_nonneg : ∀ i j, 0 ≤ I.bid m i j := fun i j =>
    mul_nonneg (by linarith [hm_ge i]) (hval0 i j)
  have htopw : ∀ j, I.IsTopBid m w j := by
    intro j i'
    rw [hj j]
    simp only [Instance.bid]
    have h1 : m w = I.M := by simp [hmdef]
    rw [h1]
    exact mul_le_mul (hm_le i') (hw i') (hval0 i' 0) (by linarith)
  have hho : ∀ j, I.highestOther m w j ≤ I.val w 0 := by
    intro j
    unfold Instance.highestOther
    refine (Finset.fold_max_le _).2 ⟨hval0 w 0, ?_⟩
    intro i hi
    have hiw : i ≠ w := @Finset.ne_of_mem_erase _ (fun a b => Classical.propDecidable (a = b)) _ _ _ hi
    simp only [Instance.bid, hmdef, if_neg hiw, one_mul]
    rw [hj j]; exact hw i
  refine ⟨fun i => ⟨hm_ge i, hm_le i⟩, fun i j => ?_, fun i j hpos => ?_, fun j => ?_, fun i => ?_,
    fun i hi => ?_⟩
  · simp only [hxdef]; split_ifs <;> norm_num
  · have hiw : i = w := by
      by_contra h; simp [hxdef, h] at hpos
    subst hiw
    exact ⟨htopw j, by rw [heff]; exact hbid_nonneg _ j⟩
  · have hsum : ∑ i, x i j = 1 := by simp [hxdef]
    rw [hsum]
    exact ⟨le_rfl, fun h => absurd h (lt_irrefl 1)⟩
  · rw [Fin.sum_univ_one, Fin.sum_univ_one]
    by_cases hiw : i = w
    · subst hiw
      simp only [hxdef, if_pos rfl, one_mul]
      unfold Instance.price
      rw [heff]
      exact max_le (hval0 _ 0) (hho 0)
    · simp [hxdef, hiw]
  · have hiw : i ≠ w := by
      intro h; apply hi; simp [hmdef, h]
    simp [hxdef, hiw]
