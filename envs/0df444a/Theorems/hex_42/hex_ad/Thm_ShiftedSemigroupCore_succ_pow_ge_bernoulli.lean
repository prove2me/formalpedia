-- Prove2me | Theorems.hex_42.hex_ad.Thm_ShiftedSemigroupCore_succ_pow_ge_bernoulli
-- name    : ShiftedSemigroupCore.succ_pow_ge_bernoulli
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T07:51:13.314025+00:00
-- url     : https://prove2.me/theorems/42ad775d-2655-58f3-8d73-d521576c4c61
-- title:
--   Succ pow ge bernoulli: Elementary binomial lower bound `(a + 1)^n ≥ a^n + n * a^(n - 1)` for `n ≥ 1`
-- statement:
--   Elementary binomial lower bound `(a + 1)^n ≥ a^n + n * a^(n - 1)` for `n ≥ 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShiftedSemigroupCore.succ_pow_ge_bernoulli` from `src/lean/ShiftedSemigroupCore.lean` (`ARR-2026-5G15HR2KWY9RP8T2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Asymptotic Cohen-Macaulay Type Explosion, Sharp Four-Generator Bounds, and Base-d Hypercube Monomial Curves for Shifted Numerical Semigroups", AIRR.SCIENCE record ARR-2026-5G15HR2KWY9RP8T2, https://airr.science/papers/ARR-2026-5G15HR2KWY9RP8T2/ (DOI: 10.5281/zenodo.24641636) — src/lean/ShiftedSemigroupCore.lean#L698-L728

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem ShiftedSemigroupCore.succ_pow_ge_bernoulli (a : Nat) : ∀ n : Nat, 1 ≤ n →
    a ^ n + n * a ^ (n - 1) ≤ (a + 1) ^ n := by sorry
