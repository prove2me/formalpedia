-- Prove2me | solution 1 for MegiddoLP.FixedDim.lp_feasibility_linear_time
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:44:42.259402+00:00
-- url     : https://prove2.me/submissions/ff312b30-40a6-44db-8c5c-50f808351848

import Theorems.hex_b7.hex_49.Thm_MegiddoLP_LL_compile_correct
import Theorems.hex_44.hex_94.Thm_MegiddoLP_LL_lp_program

open Matrix LinearOptimization SmaleNinth

theorem solution (d : ℕ) :
    ∃ (R : RAMProgram) (C : ℕ),
      ∀ (n : ℕ) (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ),
        ∃ result : Bool,
          RAMDecidesInTime R (encodeLP A b) (C * (n + 1)) result ∧
          (result = true ↔ (polyhedron A b).Nonempty) := by
  obtain ⟨W, V, P, hW, hwf, C, hC⟩ := MegiddoLP.LL.lp_program d
  obtain ⟨M, hM⟩ := MegiddoLP.LL.compile_correct W V P hW hwf
  refine ⟨MegiddoLP.LL.mainProgram W V P, M * (C + 1), fun n A b => ?_⟩
  obtain ⟨E', c, hex, hc, hiff⟩ := hC n A b
  refine ⟨decide (0 < E'.sc 0), ?_, by simpa using hiff⟩
  have h := hM (encodeLP A b) E' c hex
  obtain ⟨t, ht, hh⟩ := h
  refine ⟨t, le_trans ht ?_, hh⟩
  have : c + 1 ≤ (C + 1) * (n + 1) := by nlinarith
  calc M * (c + 1) ≤ M * ((C + 1) * (n + 1)) := Nat.mul_le_mul_left _ this
    _ = M * (C + 1) * (n + 1) := by ring
