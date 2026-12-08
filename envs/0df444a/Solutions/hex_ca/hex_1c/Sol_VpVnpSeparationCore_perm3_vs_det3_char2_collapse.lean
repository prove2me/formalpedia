-- Prove2me | solution 1 for VpVnpSeparationCore.perm3_vs_det3_char2_collapse
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T07:36:03.607111+00:00
-- url     : https://prove2.me/submissions/a0709f7b-f51d-4eb0-81a9-15a44f8faff8

import Definitions.hex_1b.hex_11.Def_VpVnpSeparationCore_91RAWQ

open VpVnpSeparationCore

theorem solution (M : Mat3) :
    (perm3 M - det3 M =
      2 * (M.a11 * (M.a23 * M.a32) + M.a12 * (M.a21 * M.a33) + M.a13 * (M.a22 * M.a31))) ∧
    ((perm3 M - det3 M) % 2 = 0) := by
  have hdiff : perm3 M - det3 M =
      2 * (M.a11 * (M.a23 * M.a32) + M.a12 * (M.a21 * M.a33) + M.a13 * (M.a22 * M.a31)) := by
    unfold perm3 det3
    simp only [Int.mul_add, Int.mul_sub]
    omega
  refine ⟨hdiff, ?_⟩
  rw [hdiff]
  exact Int.mul_emod_right 2 _
