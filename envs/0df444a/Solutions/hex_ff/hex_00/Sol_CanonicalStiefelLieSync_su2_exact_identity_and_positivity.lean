-- Prove2me | solution 1 for CanonicalStiefelLieSync.su2_exact_identity_and_positivity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:23:01.21493+00:00
-- url     : https://prove2.me/submissions/b2fc2476-75bd-491e-be01-04e647d4e346

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9
import Theorems.hex_59.hex_1e.Thm_CanonicalStiefelLieSync_expr4_eq_of_norm

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem solution (C M : Int) (hM : 0 < M) (hC : C < 2 * M) :
    4 * ((2 * M - C) * (2 * M - C)) +
      (4 * (M * C) + 2 * (C * C) - 4 * (C * C - 2 * (M * M)) - 8 * (M * M)) =
    2 * ((2 * M - C) * (4 * M - C)) ∧
    0 < 2 * ((2 * M - C) * (4 * M - C)) := by
  refine ⟨expr4_eq_of_norm su2_lhs su2_rhs rfl C M 0 0, ?_⟩
  have h1 : 0 < 2 * M - C := by omega
  have h2 : 0 < 4 * M - C := by omega
  have hp := Int.mul_pos h1 h2
  omega
