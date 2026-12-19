-- Prove2me | solution 1 for AutobidInapprox.seq_poa_multiplier_spread
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:18:21.316058+00:00
-- url     : https://prove2.me/submissions/eaab0afe-a2bc-4eda-b019-19aca4ef9ebb

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical
open AutobidInapprox

namespace SQMS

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

variable {N S : Type} [Fintype N] [Fintype S]

/-- Welfare of the top-value bidders. -/
def Aq (I : Instance N S) (istar : S → N) (xx : N → S → ℝ) : ℝ :=
  ∑ j, xx (istar j) j * I.val (istar j) j

/-- Welfare of the other winners. -/
def Bq (I : Instance N S) (istar : S → N) (xx : N → S → ℝ) : ℝ :=
  ∑ j, ∑ w, (if w = istar j then 0 else xx w j * I.val w j)

/-- Payments of the other winners. -/
def Pq (I : Instance N S) (istar : S → N) (mm : N → ℝ) (xx : N → S → ℝ) : ℝ :=
  ∑ j, ∑ w, (if w = istar j then 0 else xx w j * I.highestOther mm w j)

theorem round (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (istar : S → N)
    (mm : N → ℝ) (xx : N → S → ℝ) (hm : ∀ i, 1 ≤ mm i) (hx : ∀ i j, 0 ≤ xx i j)
    (htop : ∀ i j, 0 < xx i j → I.IsTopBid mm i j) (hfull : ∀ j, ∑ i, xx i j = 1) :
    (∑ i, ∑ j, xx i j * I.val i j = Aq I istar xx + Bq I istar xx) ∧ 0 ≤ Bq I istar xx ∧
    Pq I istar mm xx ≤ ∑ i, ∑ j, xx i j * I.highestOther mm i j ∧
    ∑ j, I.val (istar j) j ≤ Aq I istar xx + Pq I istar mm xx ∧
    (Bq I istar xx = 0 → Pq I istar mm xx = 0) := by
  have hho0 : ∀ i j, 0 ≤ I.highestOther mm i j := fun i j =>
    (Finset.le_fold_max 0).2 (Or.inl le_rfl)
  have hBj0 : ∀ j, 0 ≤ ∑ w, (if w = istar j then 0 else xx w j * I.val w j) := fun j =>
    Finset.sum_nonneg fun w _ => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (hx w j) (hv w j)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.sum_comm]
    unfold Aq Bq
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => split_at (fun w => xx w j * I.val w j) (istar j)
  · exact Finset.sum_nonneg fun j _ => hBj0 j
  · unfold Pq
    rw [Finset.sum_comm (f := fun i j => xx i j * I.highestOther mm i j)]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun w _ => ?_
    split_ifs
    · exact mul_nonneg (hx w j) (hho0 w j)
    · exact le_rfl
  · unfold Aq Pq
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hbid : ∀ w, w ≠ istar j → I.val (istar j) j ≤ I.highestOther mm w j := by
      intro w hw
      have hb : I.bid mm (istar j) j ≤ I.highestOther mm w j :=
        (Finset.le_fold_max _).2 (Or.inr ⟨istar j, Finset.mem_erase.2 ⟨fun h => hw h.symm,
          Finset.mem_univ _⟩, le_rfl⟩)
      have hbv : I.val (istar j) j ≤ I.bid mm (istar j) j := by
        unfold Instance.bid
        nlinarith [hm (istar j), hv (istar j) j]
      linarith
    calc I.val (istar j) j = ∑ w, xx w j * I.val (istar j) j := by
          rw [← Finset.sum_mul, hfull j, one_mul]
      _ = xx (istar j) j * I.val (istar j) j +
          ∑ w, (if w = istar j then 0 else xx w j * I.val (istar j) j) :=
        split_at (fun w => xx w j * I.val (istar j) j) (istar j)
      _ ≤ _ := by
        apply add_le_add le_rfl
        refine Finset.sum_le_sum fun w _ => ?_
        split_ifs with hw
        · exact le_rfl
        · exact mul_le_mul_of_nonneg_left (hbid w hw) (hx w j)
  · intro hB
    unfold Bq at hB
    have hBj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hBj0 j)).1 hB
    unfold Pq
    refine Finset.sum_eq_zero fun j _ => ?_
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => by
      show 0 ≤ (if w = istar j then 0 else xx w j * I.val w j)
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (hx w j) (hv w j))).1 (hBj j (Finset.mem_univ _))
    refine Finset.sum_eq_zero fun w _ => ?_
    split_ifs with hw
    · rfl
    · have hw0 := hterm w (Finset.mem_univ _)
      rw [if_neg hw] at hw0
      rcases (hx w j).lt_or_eq with hxpos | hx0
      · have hvw : I.val w j = 0 := by
          rcases mul_eq_zero.1 hw0 with h | h
          · linarith
          · exact h
        have htw := htop w j hxpos
        have hho : I.highestOther mm w j ≤ 0 := by
          refine (Finset.fold_max_le _).2 ⟨le_rfl, fun i' _ => ?_⟩
          have := htw i'
          unfold Instance.bid at this ⊢
          rw [hvw, mul_zero] at this
          exact this
        have : I.highestOther mm w j = 0 := le_antisymm hho (hho0 w j)
        rw [this, mul_zero]
      · rw [← hx0, zero_mul]

theorem round2 (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (istar : S → N)
    (hstar : ∀ j i', I.val i' j ≤ I.val (istar j) j) (κ : ℝ)
    (mm : N → ℝ) (xx : N → S → ℝ) (hm : ∀ i, 1 ≤ mm i) (hκ : ∀ i i', mm i ≤ κ * mm i')
    (hx : ∀ i j, 0 ≤ xx i j)
    (htop : ∀ i j, 0 < xx i j → I.IsTopBid mm i j) (hfull : ∀ j, ∑ i, xx i j = 1) :
    ∑ j, I.val (istar j) j ≤ Aq I istar xx + κ * Bq I istar xx := by
  unfold Aq Bq
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  calc I.val (istar j) j = ∑ w, xx w j * I.val (istar j) j := by
        rw [← Finset.sum_mul, hfull j, one_mul]
    _ = xx (istar j) j * I.val (istar j) j +
        ∑ w, (if w = istar j then 0 else xx w j * I.val (istar j) j) :=
      split_at (fun w => xx w j * I.val (istar j) j) (istar j)
    _ ≤ _ := by
      apply add_le_add le_rfl
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ => ?_
      split_ifs with hw
      · simp
      · rcases (hx w j).lt_or_eq with hpos | h0
        · have ht := htop w j hpos (istar j)
          unfold Instance.bid at ht
          have hv' : I.val (istar j) j ≤ κ * I.val w j := by
            have hk := hκ w (istar j)
            have hmi := hm (istar j)
            have h2 : mm (istar j) * I.val (istar j) j ≤ κ * mm (istar j) * I.val w j :=
              le_trans ht (mul_le_mul_of_nonneg_right hk (hv w j))
            have h3 : mm (istar j) * I.val (istar j) j ≤ mm (istar j) * (κ * I.val w j) := by
              linarith
            exact le_of_mul_le_mul_left h3 (by linarith)
          nlinarith [hx w j]
        · rw [← h0]; simp

end SQMS

open SQMS

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (β : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hseq : I.IsSecondPriceSeq T β m x) (κ : ℝ)
    (hκ : ∀ t ∈ Finset.Icc 1 T, ∀ i i', m t i ≤ κ * m t i') :
    κ * I.optAllocWelfare ≤
      (2 * κ - 1) * I.seqWelfare T x + (κ - 1) * (Fintype.card N : ℝ) * β := by
  obtain ⟨hT, hauc, hros⟩ := hseq
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hex : ∀ j, ∃ i, ∀ i', I.val i' j ≤ I.val i j := fun j => by
    obtain ⟨i', -, hi'⟩ := Finset.exists_max_image Finset.univ (fun i => I.val i j)
      Finset.univ_nonempty
    exact ⟨i', fun i'' => hi' i'' (Finset.mem_univ _)⟩
  choose istar hstar using hex
  set V : ℝ := ∑ j, I.val (istar j) j with hV
  have hopt : I.optAllocWelfare ≤ V := by
    apply csSup_le
    · exact ⟨_, ⟨fun i j => if i = Classical.arbitrary N then 1 else 0,
        ⟨fun i j => by dsimp only; split_ifs <;> norm_num, fun j => by simp⟩, rfl⟩⟩
    · rintro w ⟨y, hy, rfl⟩
      unfold Instance.welfare
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ => ?_
      calc ∑ i, y i j * I.val i j ≤ ∑ i, y i j * I.val (istar j) j :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hstar j i) (hy.1 i j).1
        _ = I.val (istar j) j := by rw [← Finset.sum_mul, hy.2 j, one_mul]
  have hr : ∀ t ∈ Finset.Icc 1 T, _ := fun t ht => by
    obtain ⟨hm, hx, htop, hfull⟩ := hauc t ht
    exact round I hv istar (m t) (x t) (fun i => (hm i).1) (fun i j => (hx i j).1) htop hfull
  have hr2 : ∀ t ∈ Finset.Icc 1 T, V ≤ Aq I istar (x t) + κ * Bq I istar (x t) := fun t ht => by
    obtain ⟨hm, hx, htop, hfull⟩ := hauc t ht
    exact round2 I hv istar hstar κ (m t) (x t) (fun i => (hm i).1) (hκ t ht) (fun i j => (hx i j).1)
      htop hfull
  set W : ℝ := ∑ t ∈ Finset.Icc 1 T, ∑ i, ∑ j, x t i j * I.val i j with hW
  set Pay : ℝ := ∑ t ∈ Finset.Icc 1 T, ∑ i, ∑ j, x t i j * I.highestOther (m t) i j with hPay
  have hseqW : I.seqWelfare T x = (1 / (T : ℝ)) * W := rfl
  -- summed RoS: Pay ≤ W + T * |N| * β
  have hPayW : Pay ≤ W + (T : ℝ) * ((Fintype.card N : ℝ) * β) := by
    have h1 : ∀ i, ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.highestOther (m t) i j ≤
        ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j + (T : ℝ) * β := by
      intro i
      have := hros i
      have hT' : (1 / (T : ℝ)) * (T : ℝ) = 1 := by field_simp
      have e := mul_le_mul_of_nonneg_left (ge_iff_le.mp this) hTpos.le
      have e2 : (T : ℝ) * (1 / (T : ℝ) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.highestOther (m t) i j - β)
          = ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.highestOther (m t) i j - T * β := by
        field_simp
      have e3 : (T : ℝ) * (1 / (T : ℝ) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j)
          = ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j := by
        field_simp
      linarith
    have hW' : W = ∑ i, ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j := by
      rw [hW, Finset.sum_comm]
    have hP' : Pay = ∑ i, ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.highestOther (m t) i j := by
      rw [hPay, Finset.sum_comm]
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    rw [hW', hP']
    linarith
  set Asum : ℝ := ∑ t ∈ Finset.Icc 1 T, Aq I istar (x t) with hAsum
  set Bsum : ℝ := ∑ t ∈ Finset.Icc 1 T, Bq I istar (x t) with hBsum
  set Psum : ℝ := ∑ t ∈ Finset.Icc 1 T, Pq I istar (m t) (x t) with hPsum
  have hWAB : W = Asum + Bsum := by
    rw [hW, hAsum, hBsum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t ht => (hr t ht).1
  have hPP : Psum ≤ Pay := Finset.sum_le_sum fun t ht => (hr t ht).2.2.1
  have hTV : (T : ℝ) * V ≤ Asum + Psum := by
    have : ∑ t ∈ Finset.Icc 1 T, V ≤ ∑ t ∈ Finset.Icc 1 T,
        (Aq I istar (x t) + Pq I istar (m t) (x t)) :=
      Finset.sum_le_sum fun t ht => (hr t ht).2.2.2.1
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      Finset.sum_add_distrib] at this
    exact this
  have hTV2 : (T : ℝ) * V ≤ Asum + κ * Bsum := by
    have : ∑ t ∈ Finset.Icc 1 T, V ≤ ∑ t ∈ Finset.Icc 1 T,
        (Aq I istar (x t) + κ * Bq I istar (x t)) :=
      Finset.sum_le_sum fun t ht => hr2 t ht
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum] at this
    exact this
  have hκ1 : 1 ≤ κ := by
    have h1 : 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.2 ⟨le_rfl, hT⟩
    obtain ⟨hm, -⟩ := hauc 1 h1
    have h := hκ 1 h1 (Classical.arbitrary N) (Classical.arbitrary N)
    have hm1 := (hm (Classical.arbitrary N)).1
    nlinarith
  have hc : 0 ≤ κ - 1 := by linarith
  have k1 : (κ - 1) * ((T : ℝ) * V) ≤ (κ - 1) * (Asum + W + (T : ℝ) * ((Fintype.card N : ℝ) * β)) :=
    mul_le_mul_of_nonneg_left (by linarith) hc
  have hkey : (T : ℝ) * (κ * V) ≤ (2 * κ - 1) * W + (κ - 1) * (T : ℝ) * ((Fintype.card N : ℝ) * β) := by
    rw [hWAB] at k1 ⊢
    nlinarith [k1, hTV2]
  have hOV : κ * I.optAllocWelfare ≤ κ * V := mul_le_mul_of_nonneg_left hopt (by linarith)
  rw [hseqW]
  have : κ * V ≤ (2 * κ - 1) * (1 / (T : ℝ) * W) + (κ - 1) * (Fintype.card N : ℝ) * β := by
    have e : (2 * κ - 1) * (1 / (T : ℝ) * W) + (κ - 1) * (Fintype.card N : ℝ) * β
        = ((2 * κ - 1) * W + (κ - 1) * (T : ℝ) * ((Fintype.card N : ℝ) * β)) / T := by
      field_simp
    rw [e, le_div_iff₀ hTpos]
    linarith
  linarith
