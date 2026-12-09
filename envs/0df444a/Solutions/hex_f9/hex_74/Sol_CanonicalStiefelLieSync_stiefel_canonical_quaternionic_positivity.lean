-- Prove2me | solution 1 for CanonicalStiefelLieSync.stiefel_canonical_quaternionic_positivity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:21:37.748828+00:00
-- url     : https://prove2.me/submissions/067b47de-321c-48f4-a91d-355206b3778f

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem solution (d r C M : Int)
    (hdr : r ≤ d) (hM : 0 < M) (hdiff : C < r * M) :
    8 * (d - r + 1) * (M * (r * M - C)) + 8 * ((r * M - C) * (r * M - C)) ≥
    8 * (M * (r * M - C)) + 8 * ((r * M - C) * (r * M - C)) ∧
    0 < 8 * (d - r + 1) * (M * (r * M - C)) + 8 * ((r * M - C) * (r * M - C)) := by
  have hd : 0 ≤ d - r := by omega
  have hdel : 0 < r * M - C := by omega
  have hMdel : 0 < M * (r * M - C) := Int.mul_pos hM hdel
  have hextra : 0 ≤ 8 * (d - r) * (M * (r * M - C)) :=
    Int.mul_nonneg (by omega) (by omega)
  have hsq : 0 < (r * M - C) * (r * M - C) := Int.mul_pos hdel hdel
  have hsplit : 8 * (d - r + 1) * (M * (r * M - C)) =
      8 * (d - r) * (M * (r * M - C)) + 8 * (M * (r * M - C)) := by
    rw [Int.mul_add, Int.add_mul, Int.mul_one]
  rw [hsplit]
  exact ⟨by omega, by omega⟩
