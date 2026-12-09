-- Prove2me | solution 1 for MobiusLadderKPowerCore.uSeq_pell_lucas
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:25:40.423653+00:00
-- url     : https://prove2.me/submissions/b2d7cfd4-e5f5-4164-b079-fa6e83de3d36

import Definitions.hex_72.hex_2f.Def_MobiusLadderKPowerCore_9X0TCH
import Theorems.hex_ee.hex_d2.Thm_MobiusLadderKPowerCore_pell_step
import Theorems.hex_ed.hex_cb.Thm_MobiusLadderKPowerCore_u_step_combine

open MobiusLadderKPowerCore MobiusLadderKPowerCore.Mat2

theorem solution (m : Nat) :
    uSeq m = -(altSign m) * pellLucas m * pell m ∧
    uSeq (m + 1) = altSign m * pellLucas (m + 1) * pell (m + 1) := by
  induction m with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨h0, h1⟩
    constructor
    · rw [h1]
      change altSign k * pellLucas (k + 1) * pell (k + 1) =
             -(-(altSign k)) * pellLucas (k + 1) * pell (k + 1)
      rw [Int.neg_neg]
    · change -6 * uSeq (k + 1) - uSeq k = altSign (k + 1) * pellLucas (k + 2) * pell (k + 2)
      rw [h1, h0]
      have hL2 : pellLucas (k + 2) = 2 * pellLucas (k + 1) + pellLucas k := rfl
      have hP2 : pell (k + 2) = 2 * pell (k + 1) + pell k := rfl
      have hS1 : altSign (k + 1) = -(altSign k) := rfl
      have ⟨hLk, hPk⟩ := pell_step k
      rw [hL2, hP2, hS1, hLk, hPk]
      have hL3 : 2 * (pellLucas k + 2 * pell k) + pellLucas k = 3 * pellLucas k + 4 * pell k := by omega
      have hP3 : 2 * (pellLucas k + pell k) + pell k = 2 * pellLucas k + 3 * pell k := by omega
      rw [hL3, hP3]
      exact u_step_combine (altSign k) (pellLucas k) (pell k)
