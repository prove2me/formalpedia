-- Prove2me | solution 1 for ThreshRankBIS.eq_16
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:45:28.343146+00:00
-- url     : https://prove2.me/submissions/c97d91e8-bfd7-4e09-bbd4-9073e1808354

import Mathlib
import Definitions.hex_a3.hex_c9.Def_ThreshRankBIS_SatisfiesEq7
import Definitions.hex_04.hex_35.Def_ThreshRankBIS_mWeight
import Theorems.hex_f5.hex_57.Thm_ThreshRankBIS_eq_13_14
import Theorems.hex_77.hex_ac.Thm_ThreshRankBIS_lemma_10
import Theorems.hex_00.hex_98.Thm_ThreshRankBIS_lemma_11

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS.Dev.Eq16
open ThreshRankBIS

theorem card_small (n m : ℕ) :
    #((univ : Finset (Finset (Fin n))).filter (fun H => #H ≤ m)) ≤
      ∑ j ∈ range (min n m + 1), n.choose j := by
  classical
  have : (univ : Finset (Finset (Fin n))).filter (fun H => #H ≤ m) ⊆
      (range (min n m + 1)).biUnion (fun j => (univ : Finset (Fin n)).powersetCard j) := by
    intro H hH
    rw [mem_filter] at hH
    rw [mem_biUnion]
    refine ⟨#H, ?_, mem_powersetCard.2 ⟨subset_univ _, rfl⟩⟩
    have : #H ≤ n := by simpa using card_le_univ H
    have := hH.2
    rw [mem_range]; omega
  refine (card_le_card this).trans (card_biUnion_le.trans (le_of_eq ?_))
  exact sum_congr rfl (fun j _ => by rw [card_powersetCard, card_univ, Fintype.card_fin])

theorem sum_choose_bound (n d : ℕ) (a L : ℝ) (ha : 0 < a) (hL : 0 ≤ L) (m : ℕ) (hm : m ≤ ⌊L⌋₊) :
    (∑ j ∈ range (min n m + 1), (n.choose j : ℝ)) ≤
      Real.exp (a * d * L + n * Real.exp (-(a * d))) := by
  have hz0 : 0 < Real.exp (-(a * d)) := Real.exp_pos _
  have hz1 : Real.exp (-(a * d)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have : (0:ℝ) ≤ a * d := by positivity
    linarith
  have h := (ThreshRankBIS.eq_13_14.1 n L _ hL hz0 hz1)
  have h1 : (∑ j ∈ range (min n m + 1), (n.choose j : ℝ)) ≤
      ∑ j ∈ range (min n ⌊L⌋₊ + 1), (n.choose j : ℝ) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => Nat.cast_nonneg _)
  refine h1.trans ((h.1.trans h.2).trans (le_of_eq ?_))
  rw [Real.rpow_def_of_pos hz0, Real.log_exp, ← Real.exp_add]
  congr 1; ring

end ThreshRankBIS.Dev.Eq16

set_option maxHeartbeats 600000 in
open ThreshRankBIS ThreshRankBIS.Dev.Eq16 in
theorem ThreshRankBIS.chk_eq_16 (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (lam0 : ℝ) (hlam0 : 0 < lam0) :
    ∃ a c θ : ℝ, 0 < a ∧ 0 < c ∧ 0 < θ ∧ θ ≤ 1 / 16 ∧
      ∀ {n d : ℕ} (E : Fin n → Fin n → Bool), IsRegular E d → 1 ≤ d → 0 < n →
      ∀ 𝒞 : Finset (Finset (V n)), SatisfiesEq7 ρ E 𝒞 →
      ∀ lam : ℝ, lam0 ≤ lam → ∀ w t : ℕ, 1 ≤ t →
        mWeight E lam w t ≤
            (#𝒞 : ℝ) * Real.exp (3 * n * Real.exp (-(a * d))) * (1 + lam) ^ (-(θ * t / 2)) ∧
          (#𝒞 : ℝ) * Real.exp (3 * n * Real.exp (-(a * d))) * (1 + lam) ^ (-(θ * t / 2)) ≤
            (#𝒞 : ℝ) * Real.exp (3 * n * Real.exp (-(a * d)) - c * t) := by
  classical
  obtain ⟨θ, hθ0, hθ, h11⟩ := ThreshRankBIS.lemma_11 lam0 hlam0
  set κ := kappa ρ with hκ
  set s0 := Real.log (1 + lam0) with hs0
  have hs : 0 < s0 := Real.log_pos (by linarith)
  set C2 : ℝ := 4 * κ + (16 + 16 * κ) / θ with hC2
  have hC20 : 0 < C2 := by
    have : 0 < (16 + 16 * (κ:ℝ)) / θ := by positivity
    have : (0:ℝ) ≤ 4 * κ := by positivity
    rw [hC2]; linarith
  set a := θ * s0 / (2 * C2) with ha
  have ha0 : 0 < a := by positivity
  refine ⟨a, θ * s0 / 2, θ, ha0, by positivity, hθ0, hθ, ?_⟩
  intro n d E hreg hd hn 𝒞 h7 lam hlam w t ht
  have hlp : 0 < lam := lt_of_lt_of_le hlam0 hlam
  set q := 1 + lam with hq
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hsq : s0 ≤ Real.log q := Real.log_le_log (by linarith) (by linarith)
  have ht0 : (0:ℝ) ≤ t := Nat.cast_nonneg _
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  constructor
  swap
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [Real.rpow_def_of_pos hq0, ← Real.exp_add, Real.exp_le_exp]
    have : θ * s0 * t ≤ θ * Real.log q * t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hθ0.le) ht0
    nlinarith
  obtain ⟨Ft, hFtc, hFt⟩ := ThreshRankBIS.lemma_10 E hreg hd hn ρ hρ0 hρ1 𝒞 h7 t
  rw [← hκ] at hFtc hFt
  obtain ⟨dec, hdec⟩ := h11 E hreg hd hn
  set r := κ * (t + 1) with hr
  set h := 2 * (t + r) with hh
  choose Pairs hP1 hP2 hP3 hP4 using fun F0 => hdec t h ht F0
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  set ψ := θ * d / 4 with hψ
  have hψ0 : 0 < ψ := by positivity
  set L2 : ℝ := h / ψ with hL2
  set L3 : ℝ := 2 * t / ψ with hL3
  set L1 : ℝ := 2 * r / d with hL1
  have hL10 : 0 ≤ L1 := by positivity
  have hL20 : 0 ≤ L2 := by positivity
  have hL30 : 0 ≤ L3 := by positivity
  set v : ℝ := n * Real.exp (-(a * d)) with hv
  have hFtR : (#Ft : ℝ) ≤ #𝒞 * Real.exp (a * d * L1 + v) := by
    have h1 : (#Ft : ℝ) ≤ #𝒞 * ∑ j ∈ range (min n (2 * r / d) + 1), (n.choose j : ℝ) := by
      exact_mod_cast hFtc
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    refine sum_choose_bound n d a L1 ha0 hL10 _ (Nat.le_floor ?_)
    refine (Nat.cast_div_le).trans (le_of_eq ?_)
    rw [hL1]; push_cast; ring
  have hsmall : ∀ L : ℝ, 0 ≤ L →
      (#((univ : Finset (Finset (Fin n))).filter (fun H => #H ≤ ⌊L⌋₊)) : ℝ) ≤
        Real.exp (a * d * L + v) := by
    intro L hL
    have h1 := card_small n ⌊L⌋₊
    refine le_trans ?_ (sum_choose_bound n d a L ha0 hL ⌊L⌋₊ le_rfl)
    exact_mod_cast h1
  set Xs := (univ : Finset (Finset (Fin n))).filter (fun H => #H ≤ ⌊L2⌋₊) with hXs
  set Ys' := (univ : Finset (Finset (Fin n))).filter (fun H => #H ≤ ⌊L3⌋₊) with hYs
  have hPc : ∀ F0, (#(Pairs F0) : ℝ) ≤ Real.exp (a * d * L2 + v) * Real.exp (a * d * L3 + v) := by
    intro F0
    have hsub : Pairs F0 ⊆ (Xs ×ˢ Ys').image (fun p => dec F0 p.1 p.2) := by
      intro p hp
      obtain ⟨HX, HY, h1, h2, h3⟩ := hP3 F0 p hp
      rw [mem_image]
      refine ⟨(HX, HY), mem_product.2 ⟨?_, ?_⟩, h3⟩
      · rw [hXs, mem_filter]; exact ⟨mem_univ _, Nat.le_floor h1⟩
      · rw [hYs, mem_filter]; exact ⟨mem_univ _, Nat.le_floor h2⟩
    have h1 : #(Pairs F0) ≤ #Xs * #Ys' := by
      rw [← card_product]; exact (card_le_card hsub).trans card_image_le
    have h2 : (#(Pairs F0) : ℝ) ≤ #Xs * #Ys' := by exact_mod_cast h1
    exact h2.trans (mul_le_mul (hsmall L2 hL20) (hsmall L3 hL30) (Nat.cast_nonneg _)
      (Real.exp_pos _).le)
  -- weight
  set G : Finset (Fin n) × Finset (Fin n) → Finset (Finset (Fin n)) := fun p =>
    (Hwt E w t).filter (fun B => closure E B ⊆ p.1 ∧ p.2 ⊆ nbhd E B) with hG
  have hcover : ∀ B ∈ Hwt E w t, ∃ F0 ∈ Ft, ∃ p ∈ Pairs F0, B ∈ G p := by
    intro B hB
    have hB' := hB
    rw [Hwt, mem_filter] at hB'
    obtain ⟨_, hw, hc⟩ := hB'
    set A := closure E B with hA
    have hNA : nbhd E A = nbhd E B := by
      ext y
      simp only [nbhd, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, hE⟩
        rw [hA, closure, mem_filter] at hx
        have := hx.2 (show y ∈ nbhd E {x} by simp [nbhd, hE])
        simpa [nbhd] using this
      · rintro ⟨x, hx, hE⟩
        refine ⟨x, ?_, hE⟩
        rw [hA, closure, mem_filter]
        refine ⟨mem_univ _, fun z hz => ?_⟩
        simp only [nbhd, mem_filter, mem_univ, true_and, mem_singleton, exists_eq_left] at hz ⊢
        exact ⟨x, hx, hz⟩
    have hAcl : closure E A = A := by
      conv_lhs => unfold closure
      rw [hNA]; rfl
    have hdef : deficit E A = t := by
      unfold deficit; rw [hNA, hAcl, hw, hc]; ring
    obtain ⟨F0, hF0, hF0N, hF0c⟩ := hFt A hAcl hdef
    obtain ⟨p, hp, hAp, hpA⟩ := hP2 F0 A hAcl hdef hF0N hF0c
    refine ⟨F0, hF0, p, hp, ?_⟩
    rw [hG]
    exact mem_filter.2 ⟨hB, hAp, hNA ▸ hpA⟩
  have hsum : ∑ B ∈ Hwt E w t, lam ^ #B ≤ ∑ F0 ∈ Ft, ∑ p ∈ Pairs F0, ∑ B ∈ G p, lam ^ #B := by
    have h1 : ∀ B ∈ Hwt E w t, lam ^ #B ≤
        ∑ F0 ∈ Ft, ∑ p ∈ Pairs F0, if B ∈ G p then lam ^ #B else 0 := by
      intro B hB
      obtain ⟨F0, hF0, p, hp, hBp⟩ := hcover B hB
      have h2 : lam ^ #B ≤ ∑ p ∈ Pairs F0, if B ∈ G p then lam ^ #B else 0 := by
        refine le_trans (le_of_eq (by rw [if_pos hBp]))
          (single_le_sum (f := fun p => if B ∈ G p then lam ^ #B else 0) (fun _ _ => ?_) hp)
        split_ifs <;> positivity
      refine h2.trans (single_le_sum
        (f := fun F0 => ∑ p ∈ Pairs F0, if B ∈ G p then lam ^ #B else 0)
        (fun _ _ => sum_nonneg (fun _ _ => ?_)) hF0)
      split_ifs <;> positivity
    refine (sum_le_sum h1).trans (le_of_eq ?_)
    rw [sum_comm]
    refine sum_congr rfl (fun F0 _ => ?_)
    rw [sum_comm]
    refine sum_congr rfl (fun p _ => ?_)
    rw [sum_ite_mem, inter_eq_right.2]
    rw [hG]; exact filter_subset _ _
  have hW : mWeight E lam w t ≤ ∑ F0 ∈ Ft, ∑ p ∈ Pairs F0, q ^ (-(θ * t)) := by
    unfold mWeight
    rw [← hq]
    refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (by positivity))).trans ?_
    rw [mul_sum]
    refine sum_le_sum (fun F0 _ => ?_)
    rw [mul_sum]
    exact sum_le_sum (fun p hp => hP4 F0 p hp w lam hlam)
  set X := Real.exp (a * d * L2 + v) * Real.exp (a * d * L3 + v) with hX
  have hW2 : mWeight E lam w t ≤ (#𝒞 * Real.exp (a * d * L1 + v)) * X * q ^ (-(θ * t)) := by
    refine hW.trans ?_
    have h1 : ∀ F0 ∈ Ft, ∑ p ∈ Pairs F0, q ^ (-(θ * t)) ≤ X * q ^ (-(θ * t)) := by
      intro F0 _
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hPc F0) (Real.rpow_nonneg hq0.le _)
    refine (sum_le_sum h1).trans ?_
    rw [sum_const, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFtR (by positivity))
      (Real.rpow_nonneg hq0.le _)
  refine hW2.trans ?_
  have hbudget : a * d * L1 + a * d * L2 + a * d * L3 ≤ θ * s0 / 2 * t := by
    have hrt : (r:ℝ) ≤ 2 * κ * t := by
      rw [hr]; push_cast
      have : (κ:ℝ) * 1 ≤ κ * t := mul_le_mul_of_nonneg_left ht1 (Nat.cast_nonneg _)
      nlinarith
    have hhR : (h:ℝ) = 2 * (t + r) := by rw [hh]; push_cast; ring
    have e : a * d * L1 + a * d * L2 + a * d * L3 = a * (2 * r + (4 * h + 8 * t) / θ) := by
      rw [hL1, hL2, hL3, hψ]
      field_simp
      ring
    have h1 : 2 * (r:ℝ) + (4 * h + 8 * t) / θ ≤ C2 * t := by
      have h2 : (4 * (h:ℝ) + 8 * t) / θ ≤ (16 + 16 * κ) * t / θ := by
        refine div_le_div_of_nonneg_right ?_ hθ0.le
        rw [hhR]; nlinarith
      have e2 : C2 * t = 4 * κ * t + (16 + 16 * κ) * t / θ := by rw [hC2]; ring
      linarith
    rw [e]
    refine (mul_le_mul_of_nonneg_left h1 ha0.le).trans (le_of_eq ?_)
    rw [ha]; field_simp
  have h3 : θ * s0 / 2 * t ≤ θ * Real.log q / 2 * t :=
    mul_le_mul_of_nonneg_right (by
      have := mul_le_mul_of_nonneg_left hsq hθ0.le; linarith) ht0
  have h4 : Real.exp (a * d * L1 + v) * X ≤
      Real.exp (3 * n * Real.exp (-(a * d))) * q ^ (θ * t / 2) := by
    rw [hX, Real.rpow_def_of_pos hq0, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
      Real.exp_le_exp]
    have e : 3 * (n:ℝ) * Real.exp (-(a * d)) = 3 * v := by rw [hv]; ring
    rw [e]
    have e2 : Real.log q * (θ * t / 2) = θ * Real.log q / 2 * t := by ring
    rw [e2]
    linarith only [hbudget, h3]
  have h5 : q ^ (-(θ * t / 2)) = q ^ (θ * t / 2) * q ^ (-(θ * t)) := by
    rw [← Real.rpow_add hq0]; congr 1; ring
  rw [h5]
  have := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hq0.le (-(θ * t))))
    (Nat.cast_nonneg (α := ℝ) #𝒞)
  calc _ = (#𝒞 : ℝ) * (Real.exp (a * d * L1 + v) * X * q ^ (-(θ * t))) := by ring
    _ ≤ _ := this
    _ = _ := by ring
end

theorem solution : type_of% @ThreshRankBIS.chk_eq_16 := @ThreshRankBIS.chk_eq_16
