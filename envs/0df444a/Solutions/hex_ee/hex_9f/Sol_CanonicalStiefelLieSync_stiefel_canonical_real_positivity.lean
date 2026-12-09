-- Prove2me | solution 1 for CanonicalStiefelLieSync.stiefel_canonical_real_positivity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:20:41.281464+00:00
-- url     : https://prove2.me/submissions/2bbda38b-e708-4a87-aa04-f0577056e07c

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem solution (d r C M : Int)
    (hdr : r + 2 ≤ d) (hM : 0 < M) (hdiff : C < r * M) :
    2 * (d - r - 2) * (M * (r * M - C)) + 2 * ((r * M - C) * (r * M - C)) ≥
    2 * ((r * M - C) * (r * M - C)) ∧
    0 < 2 * (d - r - 2) * (M * (r * M - C)) + 2 * ((r * M - C) * (r * M - C)) := by
  have hd : 0 ≤ d - r - 2 := by omega
  have hdel : 0 < r * M - C := by omega
  have hMdel : 0 ≤ M * (r * M - C) := Int.mul_nonneg (by omega) (by omega)
  have hterm1 : 0 ≤ 2 * (d - r - 2) * (M * (r * M - C)) :=
    Int.mul_nonneg (by omega) hMdel
  have hsq : 0 < (r * M - C) * (r * M - C) := Int.mul_pos hdel hdel
  exact ⟨by omega, by omega⟩
