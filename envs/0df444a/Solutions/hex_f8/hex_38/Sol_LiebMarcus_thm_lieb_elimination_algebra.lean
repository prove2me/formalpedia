-- Prove2me | solution 1 for LiebMarcus.thm_lieb_elimination_algebra
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:41:16.086044+00:00
-- url     : https://prove2.me/submissions/b571caed-3fa0-4460-af14-1c0258e9a1ab

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution (D U S G Delta : Int)
    (hU : 0 ≤ U) (hDelta : 0 ≤ Delta) (hS : S ≤ D - U)
    (hB : U * G ≤ S * Delta) (hA : D ≤ Delta + G) :
    D * U ≤ D * Delta := by
  have h1 : U * D ≤ U * (Delta + G) := Int.mul_le_mul_of_nonneg_left hA hU
  rw [Int.mul_add] at h1
  have h2 : S * Delta ≤ (D - U) * Delta := Int.mul_le_mul_of_nonneg_right hS hDelta
  rw [Int.sub_mul] at h2
  have h3 : U * D = D * U := Int.mul_comm U D
  omega
