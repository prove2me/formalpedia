-- Prove2me | solution 1 for CanonicalStiefelLieSync.stiefel_canonical_master_beta4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:21:15.416904+00:00
-- url     : https://prove2.me/submissions/6c26d9b3-2e6d-48f8-aca4-2c83031bde11

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9
import Theorems.hex_59.hex_1e.Thm_CanonicalStiefelLieSync_expr4_eq_of_norm

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem solution (d r C M : Int) :
    8 * (d + r + 1) * (M * (r * M - C)) - 8 * ((r * M) * (r * M) - C * C) =
    8 * (d - r + 1) * (M * (r * M - C)) + 8 * ((r * M - C) * (r * M - C)) :=
  expr4_eq_of_norm stH_lhs stH_rhs rfl d r C M
