-- Prove2me | solution 1 for CanonicalStiefelLieSync.stiefel_canonical_norm_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:22:44.546122+00:00
-- url     : https://prove2.me/submissions/2924c9d5-7fa7-4553-b734-78e819fd0300

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem solution (d r : Int) :
    (r * (d - r) + 2 * r * (r - 1) = r * (d + r - 2)) ∧
    (2 * r * (d - r) + r * r = r * (2 * d - r)) ∧
    (4 * r * (d - r) + 8 * r * (r - 1) + 12 * r = 4 * r * (d + r + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : r * (d - r) = r * d - r * r := Int.mul_sub r d r
    have h2 : 2 * r * (r - 1) = 2 * (r * r) - 2 * r := by
      rw [Int.mul_sub, Int.mul_assoc, Int.mul_one]
    have h3 : r * (d + r - 2) = r * d + r * r - 2 * r := by
      rw [Int.mul_sub, Int.mul_add, Int.mul_comm r 2]
    omega
  · have h1 : 2 * r * (d - r) = 2 * (r * d) - 2 * (r * r) := by
      rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
    have h2 : r * (2 * d - r) = 2 * (r * d) - r * r := by
      rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm r 2, Int.mul_assoc]
    omega
  · have h1 : 4 * r * (d - r) = 4 * (r * d) - 4 * (r * r) := by
      rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
    have h2 : 8 * r * (r - 1) = 8 * (r * r) - 8 * r := by
      rw [Int.mul_sub, Int.mul_assoc, Int.mul_one]
    have h3 : 4 * r * (d + r + 1) = 4 * (r * d) + 4 * (r * r) + 4 * r := by
      rw [Int.mul_add, Int.mul_add, Int.mul_assoc, Int.mul_assoc, Int.mul_one]
    omega
