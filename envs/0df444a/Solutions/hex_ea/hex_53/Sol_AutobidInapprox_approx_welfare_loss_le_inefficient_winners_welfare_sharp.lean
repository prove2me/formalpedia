-- Prove2me | solution 1 for AutobidInapprox.approx_welfare_loss_le_inefficient_winners_welfare_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:11:26.332533+00:00
-- url     : https://prove2.me/submissions/b3467b04-149f-4428-879e-18b3d801055a

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Theorems.hex_0b.hex_47.Thm_AutobidInapprox_approx_welfare_loss_le_inefficient_winners_cap_tight

noncomputable section
open Classical
open AutobidInapprox

theorem solution (M β : ℝ) (hM1 : 1 < M)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsApproxEquilibrium β m x ∧
      ∑ i, (if ∃ j, 0 < x i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then ∑ j, x i j * I.val i j else 0) = (1 - β) * M ∧
      (1 - β) * (I.optAllocWelfare - I.welfare x) = (1 - β) * (M - 1 + β) := by
  obtain ⟨I, m, x, hIM, hV, hNR, heq, hW, hO, hkey⟩ :=
    approx_welfare_loss_le_inefficient_winners_cap_tight M β hM1.le hβ0 hβ1
  refine ⟨I, m, x, hIM, hV, hNR, heq, ?_, by rw [hO, hW]; ring⟩
  rw [hIM, hO, hW] at hkey
  have hne : M - (1 - β) ≠ 0 := by intro h; linarith
  apply mul_left_cancel₀ hne
  rw [← hkey]; ring
