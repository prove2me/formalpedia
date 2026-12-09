-- Prove2me | solution 1 for CanonicalStiefelLieSync.su5_center_trap_exact_quadratic_field
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:25:15.451183+00:00
-- url     : https://prove2.me/submissions/3d279271-4f0f-42d2-b5cb-8fcf493490f3

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem solution :
    Z5.add (Z5.sub z5_u5 (Z5.scale 20 z5_u3)) (Z5.scale 80 z5_u) = ⟨64, 0⟩ ∧
    (1 * 1 < (5 : Int)) ∧
    (2 ^ 2 - 1 ^ 2 - 1 = (2 : Nat)) ∧
    (2 ^ 3 - 1 ^ 3 - 1 = (6 : Nat)) ∧
    (2 ^ 4 - 1 ^ 4 - 1 = (14 : Nat)) ∧
    (3 ^ 4 - 2 ^ 4 - 1 = (64 : Nat)) := by
  decide
