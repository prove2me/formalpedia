-- Prove2me | solution 1 for AutobidInapprox.welfare_loss_eq_revenue_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:56:44.918599+00:00
-- url     : https://prove2.me/submissions/72ff8d8d-7180-47ee-a5f0-a2d1b1498efc

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_71.hex_98.Thm_AutobidInapprox_welfare_loss_le_revenue
import Theorems.hex_2c.hex_6d.Thm_AutobidInapprox_welfare_loss_lt_revenue
import Theorems.hex_98.hex_fd.Thm_AutobidInapprox_welfare_loss_eq

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) :
    (I.optAllocWelfare - I.welfare x = I.revenue m x ↔ I.revenue m x = 0) ∧
    (I.revenue m x = 0 → I.welfare x = I.optAllocWelfare) := by
  have hle := (welfare_loss_le_revenue I hv hNR m x heq).1
  have hlt := welfare_loss_lt_revenue I hv hNR m x heq
  obtain ⟨hm, hx, -, hfull, -, -⟩ := heq
  have heff : ∀ i j, I.effReserve i j = 0 := fun i j => by
    unfold Instance.effReserve; rw [hNR.1 j, hNR.2 i j]; simp
  have hho0 : ∀ i j, 0 ≤ I.highestOther m i j := fun i j =>
    (Finset.le_fold_max 0).2 (Or.inl le_rfl)
  have hp0 : ∀ i j, 0 ≤ I.price m i j := fun i j =>
    (hho0 i j).trans (le_max_right _ _)
  have hrev0 : 0 ≤ I.revenue m x := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hx i j).1 (hp0 i j)
  have hfull1 : ∀ j, ∑ i, x i j = 1 := by
    intro j
    rcases (hfull j).1.lt_or_eq with hlt1 | h1
    · exfalso
      obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => I.bid m i j)
        Finset.univ_nonempty
      have := ((hfull j).2 hlt1 i0 (fun i' => hi0 i' (Finset.mem_univ _))).1
      rw [heff] at this; exact lt_irrefl _ this
    · exact h1
  have hgap : 0 ≤ I.optAllocWelfare - I.welfare x := by
    rw [welfare_loss_eq I x ⟨hx, hfull1⟩]
    refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => ?_
    exact mul_nonneg (hx i j).1 (by
      linarith [Finset.le_sup' (fun i' => I.val i' j) (Finset.mem_univ i)])
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · by_contra hne
    have := hlt (lt_of_le_of_ne hrev0 (Ne.symm hne))
    linarith
  · rw [h] at hle ⊢; linarith
  · rw [h] at hle; linarith
