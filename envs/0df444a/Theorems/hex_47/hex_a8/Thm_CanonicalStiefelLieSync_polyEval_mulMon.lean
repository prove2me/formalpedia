-- Prove2me | Theorems.hex_47.hex_a8.Thm_CanonicalStiefelLieSync_polyEval_mulMon
-- name    : CanonicalStiefelLieSync.polyEval_mulMon
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:15:18.895369+00:00
-- url     : https://prove2.me/theorems/47a8f123-cad1-5191-a738-97ee12705c5a
-- title:
--   Poly Eval mul Mon (ARR-2026-6RV8JCRV0X9GNAQ9)
-- statement:
--   Formalized theorem `CanonicalStiefelLieSync.polyEval_mulMon` from **The Canonical Stiefel-Lie Synchronization Dichotomy: Nonlinear Real and Quaternionic Stiefel Benignness (St_R, St_H, Sp(d)), Complex Stiefel Bounds, and the Exact SU(4) -> SU(5) Center-Trap Phase Transition** (`ARR-2026-6RV8JCRV0X9GNAQ9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/CanonicalStiefelLieSync.lean` (`ARR-2026-6RV8JCRV0X9GNAQ9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Canonical Stiefel-Lie Synchronization Dichotomy: Nonlinear Real and Quaternionic Stiefel Benignness (St_R, St_H, Sp(d)), Complex Stiefel Bounds, and the Exa", AIRR.SCIENCE record ARR-2026-6RV8JCRV0X9GNAQ9, https://airr.science/papers/ARR-2026-6RV8JCRV0X9GNAQ9/ â€” lean/CanonicalStiefelLieSync.lean#L262-L274

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem CanonicalStiefelLieSync.polyEval_mulMon (m : Mon4) (c : Int) (p : Poly4) (x0 x1 x2 x3 : Int) :
    polyEval (polyMulMon m c p) x0 x1 x2 x3 = (c * monEval m x0 x1 x2 x3) * polyEval p x0 x1 x2 x3 := by sorry
