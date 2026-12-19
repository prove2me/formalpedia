-- Prove2me | solution 1 for AutobidInapprox.approx_welfare_loss_lt_revenue
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:03:38.624493+00:00
-- url     : https://prove2.me/submissions/f0a1c4c6-54ba-43e2-a45b-cf8c85846f6d

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical
open AutobidInapprox

namespace AWLT

theorem split_at {N : Type} [Fintype N] (f : N → ℝ) (i0 : N) :
    ∑ w, f w = f i0 + ∑ w, (if w = i0 then 0 else f w) := by
  have h : ∀ w, f w = (if w = i0 then f w else 0) + (if w = i0 then 0 else f w) := by
    intro w; split_ifs <;> simp
  calc ∑ w, f w = ∑ w, ((if w = i0 then f w else 0) + (if w = i0 then 0 else f w)) :=
        Finset.sum_congr rfl fun w _ => h w
    _ = ∑ w, (if w = i0 then f w else 0) + ∑ w, (if w = i0 then 0 else f w) :=
        Finset.sum_add_distrib
    _ = f i0 + ∑ w, (if w = i0 then 0 else f w) := by
        rw [Finset.sum_ite_eq']; simp

end AWLT

open AWLT

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (β : ℝ) (hβ1 : β < 1) (m : N → ℝ)
    (x y : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x) (hy : IsAllocation y)
    (hrevpos : 0 < I.revenue m x) :
    I.welfare y - I.welfare x < I.revenue m x := by
  obtain ⟨hm, hx, htop, hfull1, hros, -⟩ := heq
  have hv : ∀ i j, 0 ≤ I.val i j := hV.1
  have h1β : 0 < 1 - β := by linarith
  have hho0 : ∀ i j, 0 ≤ I.highestOther m i j := fun i j =>
    (Finset.le_fold_max 0).2 (Or.inl le_rfl)
  -- the top value of each item and a bidder attaining it
  set vmax : S → ℝ := fun j => Finset.univ.sup' Finset.univ_nonempty (fun i => I.val i j)
    with hvmax
  have hle_vmax : ∀ i j, I.val i j ≤ vmax j := fun i j =>
    Finset.le_sup' (fun i => I.val i j) (Finset.mem_univ i)
  have hex : ∀ j, ∃ i, vmax j = I.val i j := fun j => by
    obtain ⟨i', -, hi'⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => I.val i j)
    exact ⟨i', hi'⟩
  choose istar hstar using hex
  -- (1) the welfare of y is at most Σ_j vmax j
  have hopt : I.welfare y ≤ ∑ j, vmax j := by
    unfold Instance.welfare
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    calc ∑ i, y i j * I.val i j ≤ ∑ i, y i j * vmax j :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle_vmax i j) (hy.1 i j).1
      _ = vmax j := by rw [← Finset.sum_mul, hy.2 j, one_mul]
  -- per-item quantities
  set A : S → ℝ := fun j => x (istar j) j * I.val (istar j) j with hA
  set B : S → ℝ := fun j => ∑ w, (if w = istar j then 0 else x w j * I.val w j) with hB
  set P : S → ℝ := fun j => ∑ w, (if w = istar j then 0 else x w j * I.highestOther m w j) with hP
  have hsplitV : ∀ j, ∑ w, x w j * I.val w j = A j + B j := by
    intro j
    simp only [hA, hB]
    exact split_at (fun w => x w j * I.val w j) (istar j)
  have hPle : ∀ j, P j ≤ ∑ w, x w j * I.highestOther m w j := by
    intro j
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs
    · exact mul_nonneg (hx w j).1 (hho0 w j)
    · exact le_rfl
  have hB0 : ∀ j, 0 ≤ B j := fun j =>
    Finset.sum_nonneg fun w _ => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (hx w j).1 (hv w j)
  -- (2) vmax j ≤ A j + P j
  have hitem : ∀ j, vmax j ≤ A j + P j := by
    intro j
    have hbid : ∀ w, w ≠ istar j → vmax j ≤ I.highestOther m w j := by
      intro w hw
      have hb : I.bid m (istar j) j ≤ I.highestOther m w j :=
        (Finset.le_fold_max _).2 (Or.inr ⟨istar j, Finset.mem_erase.2 ⟨fun h => hw h.symm,
          Finset.mem_univ _⟩, le_rfl⟩)
      have hbv : I.val (istar j) j ≤ I.bid m (istar j) j := by
        unfold Instance.bid
        nlinarith [(hm (istar j)).1, hv (istar j) j]
      rw [hstar j]; linarith
    calc vmax j = ∑ w, x w j * vmax j := by rw [← Finset.sum_mul, hfull1 j, one_mul]
      _ = x (istar j) j * vmax j + ∑ w, (if w = istar j then 0 else x w j * vmax j) :=
        split_at (fun w => x w j * vmax j) (istar j)
      _ ≤ A j + P j := by
        apply add_le_add
        · simp only [hA]; rw [hstar j]
        · refine Finset.sum_le_sum fun w _ => ?_
          split_ifs with hw
          · exact le_rfl
          · exact mul_le_mul_of_nonneg_left (hbid w hw) (hx w j).1
  -- (3) if no non-optimal winner gets value, the competing prices vanish
  have hzero : ∀ j, B j = 0 → P j = 0 := by
    intro j hBj
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => by
      show 0 ≤ (if w = istar j then 0 else x w j * I.val w j)
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (hx w j).1 (hv w j))).1 hBj
    refine Finset.sum_eq_zero fun w _ => ?_
    split_ifs with hw
    · rfl
    · have hw0 := hterm w (Finset.mem_univ _)
      rw [if_neg hw] at hw0
      rcases (hx w j).1.lt_or_eq with hxpos | hx0
      · have hvw : I.val w j = 0 := by
          rcases mul_eq_zero.1 hw0 with h | h
          · linarith
          · exact h
        have htw := htop w j hxpos
        have hho : I.highestOther m w j ≤ 0 := by
          refine (Finset.fold_max_le _).2 ⟨le_rfl, fun i' _ => ?_⟩
          have := htw i'
          unfold Instance.bid at this ⊢
          rw [hvw, mul_zero] at this
          nlinarith
        have : I.highestOther m w j = 0 := le_antisymm hho (hho0 w j)
        rw [this, mul_zero]
      · rw [← hx0, zero_mul]
  -- global accounting
  have hwel : I.welfare x = ∑ j, (A j + B j) := by
    unfold Instance.welfare
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => hsplitV j
  have hrev : (1 - β) * ∑ w, ∑ j, x w j * I.highestOther m w j ≤ I.welfare x := by
    unfold Instance.welfare
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun w _ => hros w
  have hPsum : (1 - β) * ∑ j, P j ≤ I.welfare x := by
    have h1 : ∑ j, P j ≤ ∑ w, ∑ j, x w j * I.highestOther m w j :=
      calc ∑ j, P j ≤ ∑ j, ∑ w, x w j * I.highestOther m w j := Finset.sum_le_sum fun j _ => hPle j
        _ = ∑ w, ∑ j, x w j * I.highestOther m w j := Finset.sum_comm
    nlinarith
  have hOPT : I.welfare y ≤ ∑ j, A j + ∑ j, P j := by
    calc I.welfare y ≤ ∑ j, vmax j := hopt
      _ ≤ ∑ j, (A j + P j) := Finset.sum_le_sum fun j _ => hitem j
      _ = ∑ j, A j + ∑ j, P j := Finset.sum_add_distrib
  have hwel' : I.welfare x = ∑ j, A j + ∑ j, B j := by rw [hwel, Finset.sum_add_distrib]
  have heff : ∀ i j, I.effReserve i j = 0 := fun i j => by
    unfold Instance.effReserve; rw [hNR.1 j, hNR.2 i j]; simp
  have hprice : ∀ i j, I.price m i j = I.highestOther m i j := fun i j => by
    unfold Instance.price; rw [heff]; exact max_eq_right (hho0 i j)
  have hPrev : ∑ j, P j ≤ I.revenue m x := by
    have hrevEq : I.revenue m x = ∑ w, ∑ j, x w j * I.highestOther m w j := by
      unfold Instance.revenue
      simp only [hprice]
    rw [hrevEq]
    calc ∑ j, P j ≤ ∑ j, ∑ w, x w j * I.highestOther m w j := Finset.sum_le_sum fun j _ => hPle j
      _ = ∑ w, ∑ j, x w j * I.highestOther m w j := Finset.sum_comm
  rcases (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hB0 j).lt_or_eq with hBpos | hBz
  · linarith
  · have hBj : ∀ j, B j = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hB0 j)).1 hBz.symm j (Finset.mem_univ _)
    have hPz : ∑ j, P j = 0 := Finset.sum_eq_zero fun j _ => hzero j (hBj j)
    linarith
