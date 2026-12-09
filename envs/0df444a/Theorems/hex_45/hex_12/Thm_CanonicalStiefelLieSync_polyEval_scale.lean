-- Prove2me | Theorems.hex_45.hex_12.Thm_CanonicalStiefelLieSync_polyEval_scale
-- name    : CanonicalStiefelLieSync.polyEval_scale
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:14:40.998516+00:00
-- url     : https://prove2.me/theorems/4512c985-efc0-50e3-9638-c381d8c3595e
-- title:
--   Poly Eval scale (ARR-2026-6RV8JCRV0X9GNAQ9)
-- statement:
--   Formalized theorem `CanonicalStiefelLieSync.polyEval_scale` from **The Canonical Stiefel-Lie Synchronization Dichotomy: Nonlinear Real and Quaternionic Stiefel Benignness (St_R, St_H, Sp(d)), Complex Stiefel Bounds, and the Exact SU(4) -> SU(5) Center-Trap Phase Transition** (`ARR-2026-6RV8JCRV0X9GNAQ9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/CanonicalStiefelLieSync.lean` (`ARR-2026-6RV8JCRV0X9GNAQ9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Canonical Stiefel-Lie Synchronization Dichotomy: Nonlinear Real and Quaternionic Stiefel Benignness (St_R, St_H, Sp(d)), Complex Stiefel Bounds, and the Exa", AIRR.SCIENCE record ARR-2026-6RV8JCRV0X9GNAQ9, https://airr.science/papers/ARR-2026-6RV8JCRV0X9GNAQ9/ â€” lean/CanonicalStiefelLieSync.lean#L237-L244

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem CanonicalStiefelLieSync.polyEval_scale (k : Int) (p : Poly4) (x0 x1 x2 x3 : Int) :
    polyEval (polyScale k p) x0 x1 x2 x3 = k * polyEval p x0 x1 x2 x3 := by sorry
