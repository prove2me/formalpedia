-- Prove2me | solution 1 for AutobidInapprox.noreserve_equilibrium_basics
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:30:24.512968+00:00
-- url     : https://prove2.me/submissions/ab096244-dc3f-4807-9b1e-20efaccced48

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hNR : I.NoReserve) (m : N → ℝ) (x : N → S → ℝ)
    (heq : I.IsEquilibrium m x) :
    (∀ i j, I.price m i j = I.highestOther m i j ∧ 0 ≤ I.highestOther m i j) ∧
    (∀ j, ∑ i, x i j = 1) ∧ IsAllocation x ∧ (∀ i, 1 ≤ m i ∧ m i ≤ I.M) := by
  obtain ⟨hm, hx, -, hfull, -, -⟩ := heq
  have heff : ∀ i j, I.effReserve i j = 0 := fun i j => by
    unfold Instance.effReserve; rw [hNR.1 j, hNR.2 i j]; simp
  have hho0 : ∀ i j, 0 ≤ I.highestOther m i j := fun i j =>
    (Finset.le_fold_max 0).2 (Or.inl le_rfl)
  have hfull1 : ∀ j, ∑ i, x i j = 1 := by
    intro j
    rcases (hfull j).1.lt_or_eq with hlt | h1
    · exfalso
      obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => I.bid m i j)
        Finset.univ_nonempty
      have := ((hfull j).2 hlt i0 (fun i' => hi0 i' (Finset.mem_univ _))).1
      rw [heff] at this; exact lt_irrefl _ this
    · exact h1
  refine ⟨fun i j => ⟨?_, hho0 i j⟩, hfull1, ⟨hx, hfull1⟩, hm⟩
  unfold Instance.price; rw [heff]; exact max_eq_right (hho0 i j)
