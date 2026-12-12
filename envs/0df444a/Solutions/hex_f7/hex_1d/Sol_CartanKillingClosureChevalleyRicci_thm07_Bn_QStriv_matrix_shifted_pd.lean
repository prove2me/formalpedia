-- Prove2me | solution 1 for CartanKillingClosureChevalleyRicci.thm07_Bn_QStriv_matrix_shifted_pd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:20:39.516288+00:00
-- url     : https://prove2.me/submissions/59e3352a-d14e-488d-a62d-2a2569d885cc

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S
import Theorems.hex_63.hex_3e.Thm_CartanKillingClosureChevalleyRicci_horner_pos

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem solution (n : Int) (hn : 3 ≤ n) :
    let m := n - 3
    let P := 2 * n ^ 2 - 2 * n - 1
    let M := mat_Bn_QStriv_shifted n
    0 < P ∧
    M.tr = 2 * (((8 * m + 64) * m + 166) * m + 135) ∧
    M.det = n * P * (((22 * m + 176) * m + 475) * m + 399) ∧
    0 < M.tr ∧ 0 < M.det := by
  intro m P M
  have hm : 0 ≤ m := by omega
  have ep : P = (2 * m + 10) * m + 11 := by simp only [P]; grind
  have hP : 0 < P := by rw [ep]; exact horner_pos hm (horner_pos hm (by decide) (by decide)) (by decide)
  have et : M.tr = 2 * (((8 * m + 64) * m + 166) * m + 135) := by
    simp only [M, mat_Bn_QStriv_shifted, Mat2.tr]; grind
  have ed : M.det = n * P * (((22 * m + 176) * m + 475) * m + 399) := by
    simp only [M, mat_Bn_QStriv_shifted, Mat2.det, P]; grind
  have ht : 0 < ((8 * m + 64) * m + 166) * m + 135 :=
    horner_pos hm (horner_pos hm (horner_pos hm (by decide) (by decide)) (by decide)) (by decide)
  have hd : 0 < ((22 * m + 176) * m + 475) * m + 399 :=
    horner_pos hm (horner_pos hm (horner_pos hm (by decide) (by decide)) (by decide)) (by decide)
  refine ⟨hP, et, ed, ?_, ?_⟩
  · rw [et]; exact Int.mul_pos (by decide) ht
  · rw [ed]; exact Int.mul_pos (Int.mul_pos (by omega) hP) hd
