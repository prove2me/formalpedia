-- Prove2me | Theorems.hex_44.hex_76.Thm_CanonicalStiefelLieSync_int_mul_eq_zero_iff
-- name    : CanonicalStiefelLieSync.int_mul_eq_zero_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:14:08.408351+00:00
-- url     : https://prove2.me/theorems/4476cea5-cfa5-5b35-ad1a-ba5f2149167d
-- title:
--   Int mul eq zero iff: Helper lemma: product of two nonnegative integers equals 0 iff one of them is 0
-- statement:
--   Helper lemma: product of two nonnegative integers equals 0 iff one of them is 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CanonicalStiefelLieSync.int_mul_eq_zero_iff` from `lean/CanonicalStiefelLieSync.lean` (`ARR-2026-6RV8JCRV0X9GNAQ9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Canonical Stiefel-Lie Synchronization Dichotomy: Nonlinear Real and Quaternionic Stiefel Benignness (St_R, St_H, Sp(d)), Complex Stiefel Bounds, and the Exa", AIRR.SCIENCE record ARR-2026-6RV8JCRV0X9GNAQ9, https://airr.science/papers/ARR-2026-6RV8JCRV0X9GNAQ9/ â€” lean/CanonicalStiefelLieSync.lean#L690-L692

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem CanonicalStiefelLieSync.int_mul_eq_zero_iff (a b : Int) (h : a * b = 0) : a = 0 ∨ b = 0 := by sorry
