-- Prove2me | solution 1 for AutobidInapprox.approx_poa_cap_capped_surplus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:20:42.951772+00:00
-- url     : https://prove2.me/submissions/a7b1f97b-dd02-437a-84f5-01f0b6346069

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_b4.hex_d0.Thm_AutobidInapprox_approx_welfare_loss_le_revenue_cap

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (m : N → ℝ) (x y : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x) (hy : IsAllocation y) :
    I.M * I.welfare y +
      (I.M - 1 + β) *
        ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.highestOther m i j) else 0) ≤
      (2 * I.M - 1 + β) * I.welfare x +
        β * (I.M - 1 + β) *
          ∑ i, (if m i = I.M then 0 else ∑ j, x i j * I.highestOther m i j) := by
  have hl := approx_welfare_loss_le_revenue_cap I hV hNR β hβ0 hβ1 m x y heq hy
  have hros := heq.2.2.2.2.1
  have heff : ∀ i j, I.effReserve i j = 0 := fun i j => by
    unfold Instance.effReserve; rw [hNR.1 j, hNR.2 i j]; simp
  have hho0 : ∀ i j, 0 ≤ I.highestOther m i j := fun i j =>
    (Finset.le_fold_max 0).2 (Or.inl le_rfl)
  have hrev : I.revenue m x = ∑ i, ∑ j, x i j * I.highestOther m i j := by
    unfold Instance.revenue
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold Instance.price; rw [heff, max_eq_right (hho0 i j)]
  have hgap : ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.highestOther m i j) else 0) -
      β * ∑ i, (if m i = I.M then 0 else ∑ j, x i j * I.highestOther m i j) ≤
      I.welfare x - ∑ i, ∑ j, x i j * I.highestOther m i j := by
    unfold Instance.welfare
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with hm
    · rw [mul_zero, sub_zero, ← Finset.sum_sub_distrib]
      exact le_of_eq (Finset.sum_congr rfl fun j _ => by ring)
    · have := hros i
      linarith
  rw [hrev] at hl
  have hk : 0 ≤ I.M - 1 + β := by have := hV.2.1; linarith
  have := mul_le_mul_of_nonneg_left hgap hk
  nlinarith
