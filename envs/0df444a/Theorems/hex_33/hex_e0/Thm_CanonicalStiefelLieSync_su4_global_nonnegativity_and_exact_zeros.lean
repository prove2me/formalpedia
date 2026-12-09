-- Prove2me | Theorems.hex_33.hex_e0.Thm_CanonicalStiefelLieSync_su4_global_nonnegativity_and_exact_zeros
-- name    : CanonicalStiefelLieSync.su4_global_nonnegativity_and_exact_zeros
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:14:49.601625+00:00
-- url     : https://prove2.me/theorems/33e0e20f-4d06-5416-89ae-c5154de46800
-- title:
--   Su4 global nonnegativity and exact zeros: Theorem 14 (`SU(4)` Global Nonnegativity & Exact Classification of Zeros):
-- statement:
--   Theorem 14 (`SU(4)` Global Nonnegativity & Exact Classification of Zeros):
--       For ALL `x, y, z` with `x^2, y^2, z^2 <= M^2` (`M > 0`), the `SU(4)` trace `M^6 * T_{SU(4)}`
--       is `>= 0`, AND it vanishes IF AND ONLY IF either:
--         (i)  `x = 0 ∧ y = 0 ∧ z = 0` (`M = ±i I_4`, the Z_4-center points!), OR
--         (ii) `x^2 = y^2 = z^2 = M^2 ∧ x*y*z = M^3` (`C = 4`, i.e., `M = I_4`, synchronization!).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CanonicalStiefelLieSync.su4_global_nonnegativity_and_exact_zeros` from `lean/CanonicalStiefelLieSync.lean` (`ARR-2026-6RV8JCRV0X9GNAQ9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Canonical Stiefel-Lie Synchronization Dichotomy: Nonlinear Real and Quaternionic Stiefel Benignness (St_R, St_H, Sp(d)), Complex Stiefel Bounds, and the Exa", AIRR.SCIENCE record ARR-2026-6RV8JCRV0X9GNAQ9, https://airr.science/papers/ARR-2026-6RV8JCRV0X9GNAQ9/ â€” lean/CanonicalStiefelLieSync.lean#L694-L884

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem CanonicalStiefelLieSync.su4_global_nonnegativity_and_exact_zeros (x y z M : Int)
    (hM : 0 < M) (hx : x * x ≤ M * M) (hy : y * y ≤ M * M) (hz : z * z ≤ M * M) :
    let val :=
      5 * (((M * M * x - M * (y * z)) * (M * M * x - M * (y * z))
          + (M * M * y - M * (z * x)) * (M * M * y - M * (z * x)))
          + (M * M * z - M * (x * y)) * (M * M * z - M * (x * y)))
      + 7 * ((x * x * ((M * M - y * y) * (M * M - z * z))
            + y * y * ((M * M - z * z) * (M * M - x * x)))
            + z * z * ((M * M - x * x) * (M * M - y * y)))
      + ((x * x * (y * y) * (M * M - z * z)
        + y * y * (z * z) * (M * M - x * x))
        + z * z * (x * x) * (M * M - y * y))
    0 ≤ val ∧
    (val = 0 ↔ ((x = 0 ∧ y = 0 ∧ z = 0) ∨
                (x * x = M * M ∧ y * y = M * M ∧ z * z = M * M ∧ x * y * z = M * M * M))) := by sorry
