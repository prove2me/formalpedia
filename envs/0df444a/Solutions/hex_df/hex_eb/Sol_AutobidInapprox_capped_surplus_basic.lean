-- Prove2me | solution 1 for AutobidInapprox.capped_surplus_basic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:08:40.567374+00:00
-- url     : https://prove2.me/submissions/3535cb0b-cd39-4a34-91f6-f8ef998e0ede

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (x : N → S → ℝ)
    (heq : I.IsEquilibrium m x) :
    I.welfare x - I.revenue m x = ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) ∧
    0 ≤ ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) ∧
    ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) ≤ I.welfare x := by
  obtain ⟨-, hx, -, -, hros, hbind⟩ := heq
  have hRW : I.welfare x - I.revenue m x = ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by
    unfold Instance.welfare Instance.revenue
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hmi
    · rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    · rw [hbind i hmi, sub_self]
  have hnn : 0 ≤ ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by
    refine Finset.sum_nonneg fun i _ => ?_
    split_ifs
    · have := hros i
      have e : ∑ j, x i j * (I.val i j - I.price m i j) =
          ∑ j, x i j * I.val i j - ∑ j, x i j * I.price m i j := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [e]; linarith
    · exact le_rfl
  have hrev : 0 ≤ I.revenue m x := by
    unfold Instance.revenue
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    have hp : 0 ≤ I.price m i j :=
      le_trans ((Finset.le_fold_max 0).2 (Or.inl le_rfl)) (le_max_right _ _)
    exact mul_nonneg (hx i j).1 hp
  exact ⟨hRW, hnn, by linarith⟩
