-- Prove2me | solution 1 for AutobidInapprox.reserve_gadget_cost
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:24:04.575341+00:00
-- url     : https://prove2.me/submissions/64faa809-dcce-4ac2-bc30-f21c8024f138

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets

open AutobidInapprox

theorem solution (r v M : ℝ) (hr : 0 < r) (hv : r ≤ v) (hM : 2 < M) :
    ∃ x : Fin 3 → Fin 3 → ℝ, (reserveGadget r v M).IsEquilibrium ![1, 2, M] x ∧ x 2 2 = 1 ∧
      (reserveGadget r v M).price ![1, 2, M] 2 2 = r ∧
      (reserveGadget r v M).welfare x = 2 * r + v ∧
      (reserveGadget r v M).revenue ![1, 2, M] x = 3 * r := by
  set I := reserveGadget r v M with hI
  set m : Fin 3 → ℝ := ![1, 2, M] with hm
  let x : Fin 3 → Fin 3 → ℝ := ![![0, 1/2, 0], ![1, 1/2, 0], ![0, 0, 1]]
  have hbid : ∀ i j, 0 ≤ I.bid m i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Instance.bid, hI, hm, reserveGadget] <;> nlinarith
  -- characterization of highestOther
  have hoeq : ∀ i j c, 0 ≤ c → (∀ i', i' ≠ i → I.bid m i' j ≤ c) →
      (c = 0 ∨ ∃ i', i' ≠ i ∧ I.bid m i' j = c) → I.highestOther m i j = c := by
    intro i j c hc hall hex
    unfold Instance.highestOther
    apply le_antisymm
    · rw [Finset.fold_max_le]
      exact ⟨hc, fun i' hi' => hall i' (by simpa using hi')⟩
    · rw [Finset.le_fold_max]
      rcases hex with h | ⟨i', hne, h⟩
      · exact Or.inl h.le
      · exact Or.inr ⟨i', by simpa using hne, h.ge⟩
  have heff : ∀ i j, I.effReserve i j = 0 := by
    intro i j; simp [Instance.effReserve, hI, reserveGadget]
  have hpr : ∀ i j, I.price m i j = I.highestOther m i j := by
    intro i j
    have : 0 ≤ I.highestOther m i j := by
      unfold Instance.highestOther; rw [Finset.le_fold_max]; exact Or.inl le_rfl
    unfold Instance.price; rw [heff]; exact max_eq_right this
  have hval : I.val = ![![0, 2 * r, r], ![r / 2, r, r / 2], ![0, 0, v]] := rfl
  have hb : ∀ i j, I.bid m i j = m i * I.val i j := fun _ _ => rfl
  -- the four relevant prices
  have p01 : I.price m 0 1 = 2 * r := by
    rw [hpr]; apply hoeq _ _ _ (by linarith)
    · intro i' hi'; fin_cases i' <;> simp_all [hb, hI, hm, reserveGadget] <;> linarith
    · exact Or.inr ⟨1, by decide, by simp [Instance.bid, hI, hm, reserveGadget]; try ring⟩
  have p10 : I.price m 1 0 = 0 := by
    rw [hpr]; apply hoeq _ _ _ le_rfl
    · intro i' hi'; fin_cases i' <;> simp_all [hb, hI, hm, reserveGadget]
    · exact Or.inl rfl
  have p11 : I.price m 1 1 = 2 * r := by
    rw [hpr]; apply hoeq _ _ _ (by linarith)
    · intro i' hi'; fin_cases i' <;> simp_all [hb, hI, hm, reserveGadget] <;> linarith
    · exact Or.inr ⟨0, by decide, by simp [Instance.bid, hI, hm, reserveGadget]; try ring⟩
  have p22 : I.price m 2 2 = r := by
    rw [hpr]; apply hoeq _ _ _ hr.le
    · intro i' hi'; fin_cases i' <;> simp_all [hb, hI, hm, reserveGadget] <;> linarith
    · exact Or.inr ⟨0, by decide, by simp [Instance.bid, hI, hm, reserveGadget]; try ring⟩
  refine ⟨x, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, p22, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [hm, hI, reserveGadget] <;> linarith
  · intro i j; fin_cases i <;> fin_cases j <;> simp [x] <;> norm_num
  · intro i j hx
    refine ⟨fun i' => ?_, by rw [heff]; exact hbid i j⟩
    fin_cases i <;> fin_cases j <;> simp [x] at hx <;> fin_cases i' <;>
      simp [Instance.bid, hI, hm, reserveGadget] <;> nlinarith
  · intro j
    refine ⟨by fin_cases j <;> simp [x, Fin.sum_univ_three] <;> norm_num, fun h => ?_⟩
    exfalso; fin_cases j <;> simp [x, Fin.sum_univ_three] at h <;> norm_num at h
  · intro i
    simp only [Fin.sum_univ_three]
    fin_cases i
    · simp [x, p01, hval]
    · simp [x, p10, p11, hval]; linarith
    · simp [x, p22, hval]; linarith
  · intro i hi
    simp only [Fin.sum_univ_three]
    fin_cases i
    · simp [x, p01, hval]
    · simp [x, p10, p11, hval]; ring
    · exact absurd rfl hi
  · simp [Instance.welfare, Fin.sum_univ_three, x, hval]; ring
  · simp only [Instance.revenue, Fin.sum_univ_three]
    simp [x, p01, p10, p11, p22]; ring
