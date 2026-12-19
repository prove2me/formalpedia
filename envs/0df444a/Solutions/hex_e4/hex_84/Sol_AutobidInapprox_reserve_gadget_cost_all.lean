-- Prove2me | solution 1 for AutobidInapprox.reserve_gadget_cost_all
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:08:46.076204+00:00
-- url     : https://prove2.me/submissions/5e44a088-52f9-4556-b519-2c3de0987892

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Theorems.hex_bb.hex_b7.Thm_AutobidInapprox_lemma_B_1

noncomputable section
open Classical
open AutobidInapprox

namespace RGC

lemma ho_eq {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i : N) (j : S)
    (b : ℝ) (hb : 0 ≤ b) (h1 : ∀ i', i' ≠ i → I.bid m i' j ≤ b) (i0 : N) (hi0 : i0 ≠ i)
    (h2 : I.bid m i0 j = b) : I.highestOther m i j = b := by
  unfold Instance.highestOther
  refine le_antisymm ((Finset.fold_max_le b).2 ⟨hb, fun k hk => h1 k ?_⟩)
    ((Finset.le_fold_max b).2 (Or.inr ⟨i0, by simp [hi0], le_of_eq h2.symm⟩))
  simp at hk; exact hk

lemma zero_of_not_top {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) (i : N) (j : S) (i' : N)
    (hlt : I.bid m i j < I.bid m i' j) : x i j = 0 := by
  obtain ⟨-, hx, htop, -⟩ := heq
  by_contra hne
  have hpos : 0 < x i j := lt_of_le_of_ne (hx i j).1 (Ne.symm hne)
  have := (htop i j hpos).1 i'
  linarith

lemma price_eq {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i : N)
    (j : S) (hres : I.reserve j = 0) (hsig : I.signal i j = 0) (b : ℝ) (hb : 0 ≤ b)
    (hho : I.highestOther m i j = b) : I.price m i j = b := by
  simp [Instance.price, Instance.effReserve, hres, hsig, hho, hb]

end RGC

theorem solution (r v M : ℝ) (hr : 0 < r) (hv : r < v) (hM : 2 < M)
    (m : Fin 3 → ℝ) (x : Fin 3 → Fin 3 → ℝ)
    (heq : (reserveGadget r v M).IsEquilibrium m x) :
    x 2 2 = 1 ∧ (reserveGadget r v M).price m 2 2 = r ∧ x 1 0 = 1 ∧ x 0 1 = 1 / 2 ∧
      x 1 1 = 1 / 2 ∧ (reserveGadget r v M).welfare x = 2 * r + v ∧
      (reserveGadget r v M).revenue m x = 3 * r := by
  set I := reserveGadget r v M with hI
  obtain ⟨h0, h1, -⟩ := lemma_B_1 r v M hr (by linarith) hM m x heq
  have hm2 : 1 ≤ m 2 := (heq.1 2).1
  -- values
  have v00 : I.val 0 0 = 0 := by simp [hI, reserveGadget]
  have v01 : I.val 0 1 = 2 * r := by simp [hI, reserveGadget]
  have v02 : I.val 0 2 = r := by simp [hI, reserveGadget]
  have v10 : I.val 1 0 = r / 2 := by simp [hI, reserveGadget]
  have v11 : I.val 1 1 = r := by simp [hI, reserveGadget]
  have v12 : I.val 1 2 = r / 2 := by simp [hI, reserveGadget]
  have v20 : I.val 2 0 = 0 := by simp [hI, reserveGadget]
  have v21 : I.val 2 1 = 0 := by simp [hI, reserveGadget]
  have v22 : I.val 2 2 = v := by simp [hI, reserveGadget]
  have hres : ∀ j, I.reserve j = 0 := fun _ => rfl
  have hsig : ∀ i j, I.signal i j = 0 := fun _ _ => rfl
  -- bids
  have bid : ∀ i j, I.bid m i j = m i * I.val i j := fun _ _ => rfl
  have b00 : I.bid m 0 0 = 0 := by rw [bid, v00] <;> ring
  have b10 : I.bid m 1 0 = r := by rw [bid, v10, h1] <;> ring
  have b20 : I.bid m 2 0 = 0 := by rw [bid, v20] <;> ring
  have b01 : I.bid m 0 1 = 2 * r := by rw [bid, v01, h0] <;> ring
  have b11 : I.bid m 1 1 = 2 * r := by rw [bid, v11, h1] <;> ring
  have b21 : I.bid m 2 1 = 0 := by rw [bid, v21] <;> ring
  have b02 : I.bid m 0 2 = r := by rw [bid, v02, h0] <;> ring
  have b12 : I.bid m 1 2 = r := by rw [bid, v12, h1] <;> ring
  have b22 : r < I.bid m 2 2 := by rw [bid, v22]; nlinarith
  -- losers get nothing
  have x00 : x 0 0 = 0 := RGC.zero_of_not_top I m x heq 0 0 1 (by linarith [b00, b10])
  have x20 : x 2 0 = 0 := RGC.zero_of_not_top I m x heq 2 0 1 (by linarith [b20, b10])
  have x21 : x 2 1 = 0 := RGC.zero_of_not_top I m x heq 2 1 0 (by linarith [b21, b01])
  have x02 : x 0 2 = 0 := RGC.zero_of_not_top I m x heq 0 2 2 (by linarith [b02, b22])
  have x12 : x 1 2 = 0 := RGC.zero_of_not_top I m x heq 1 2 2 (by linarith [b12, b22])
  -- full allocation
  have hfull : ∀ j, ∀ w, I.IsTopBid m w j → ∑ i, x i j = 1 := by
    intro j w hw
    obtain ⟨hle, hlt⟩ := heq.2.2.2.1 j
    by_contra hne
    have := (hlt (lt_of_le_of_ne hle hne) w hw).1
    simp [Instance.effReserve, hres, hsig] at this
  have top10 : I.IsTopBid m 1 0 := by
    intro i'; fin_cases i' <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        linarith [b00, b10, b20, b01, b11, b21, b02, b12, b22]
  have top01 : I.IsTopBid m 0 1 := by
    intro i'; fin_cases i' <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        linarith [b00, b10, b20, b01, b11, b21, b02, b12, b22]
  have top22 : I.IsTopBid m 2 2 := by
    intro i'; fin_cases i' <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        linarith [b00, b10, b20, b01, b11, b21, b02, b12, b22]
  have s0 := hfull 0 1 top10
  have s1 := hfull 1 0 top01
  have s2 := hfull 2 2 top22
  simp only [Fin.sum_univ_three] at s0 s1 s2
  have x10 : x 1 0 = 1 := by linarith
  have x22 : x 2 2 = 1 := by linarith
  -- prices
  have p10 : I.price m 1 0 = 0 := RGC.price_eq I m 1 0 (hres 0) (hsig 1 0) 0 le_rfl
    (RGC.ho_eq I m 1 0 0 le_rfl (fun i' hi' => by
      fin_cases i'
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linarith [b00, b10, b20, b01, b11, b21, b02, b12, b22]
      · exact absurd rfl hi'
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linarith [b00, b10, b20, b01, b11, b21, b02, b12, b22]) 0 (by decide) b00)
  have p01 : I.price m 0 1 = 2 * r := RGC.price_eq I m 0 1 (hres 1) (hsig 0 1) _ (by linarith)
    (RGC.ho_eq I m 0 1 (2 * r) (by linarith) (fun i' hi' => by
      fin_cases i'
      · exact absurd rfl hi'
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linarith [b00, b10, b20, b01, b11, b21, b02, b12, b22]
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linarith [b00, b10, b20, b01, b11, b21, b02, b12, b22]) 1 (by decide) b11)
  have p11 : I.price m 1 1 = 2 * r := RGC.price_eq I m 1 1 (hres 1) (hsig 1 1) _ (by linarith)
    (RGC.ho_eq I m 1 1 (2 * r) (by linarith) (fun i' hi' => by
      fin_cases i'
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linarith [b00, b10, b20, b01, b11, b21, b02, b12, b22]
      · exact absurd rfl hi'
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linarith [b00, b10, b20, b01, b11, b21, b02, b12, b22]) 0 (by decide) b01)
  have p22 : I.price m 2 2 = r := RGC.price_eq I m 2 2 (hres 2) (hsig 2 2) _ hr.le
    (RGC.ho_eq I m 2 2 r hr.le (fun i' hi' => by
      fin_cases i'
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linarith [b00, b10, b20, b01, b11, b21, b02, b12, b22]
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linarith [b00, b10, b20, b01, b11, b21, b02, b12, b22]
      · exact absurd rfl hi') 0 (by decide) b02)
  -- Autobidder 2's RoS constraint binds
  have hIM : I.M = M := rfl
  have hpace := heq.2.2.2.2.2 1 (by rw [h1, hIM]; intro h; linarith)
  simp only [Fin.sum_univ_three, x10, x12, v10, v11, v12, p10, p11, zero_mul] at hpace
  have x11 : x 1 1 = 1 / 2 := by nlinarith
  have x01 : x 0 1 = 1 / 2 := by linarith
  refine ⟨x22, p22, x10, x01, x11, ?_, ?_⟩
  · simp only [Instance.welfare, Fin.sum_univ_three, x00, x01, x02, x10, x11, x12, x20, x21,
      x22, v00, v01, v02, v10, v11, v12, v20, v21, v22]
    ring
  · simp only [Instance.revenue, Fin.sum_univ_three, x00, x01, x02, x10, x11, x12, x20, x21,
      x22, p10, p01, p11, p22, zero_mul]
    ring
