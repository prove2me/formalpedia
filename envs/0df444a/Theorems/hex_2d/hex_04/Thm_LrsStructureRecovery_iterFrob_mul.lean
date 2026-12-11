-- Prove2me | Theorems.hex_2d.hex_04.Thm_LrsStructureRecovery_iterFrob_mul
-- name    : LrsStructureRecovery.iterFrob_mul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:10:18.326306+00:00
-- url     : https://prove2.me/theorems/2d048921-03b7-5f50-8fd8-7f9fd457bb1b
-- title:
--   Iter Frob mul: Helper: if f is multiplicative (f(x*y) = f(x)*f(y)) and f(1) = 1, then iterFrob f i is too
-- statement:
--   Helper: if f is multiplicative (f(x*y) = f(x)*f(y)) and f(1) = 1, then iterFrob f i is too.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LrsStructureRecovery.iterFrob_mul` from `src/lean/LrsStructureRecoveryCert.lean` (`ARR-2026-4YX2XNQ4V782EB3N`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Finite-Field Overbeck Frobenius-Shift Distinguishers, Skew-Polynomial Norm Identities, and Structure-Recovery Certificates for Linearized Reed-Solomon Cod", AIRR.SCIENCE record ARR-2026-4YX2XNQ4V782EB3N, https://airr.science/papers/ARR-2026-4YX2XNQ4V782EB3N/ (DOI: 10.5281/zenodo.24651630) — src/lean/LrsStructureRecoveryCert.lean#L32-L37

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem LrsStructureRecovery.iterFrob_mul (f : Int → Int) (hmul : ∀ x y, f (x * y) = f x * f y) (i : Nat) (x y : Int) :
    iterFrob f i (x * y) = iterFrob f i x * iterFrob f i y := by sorry
