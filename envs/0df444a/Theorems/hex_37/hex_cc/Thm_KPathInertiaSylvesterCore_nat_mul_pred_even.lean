-- Prove2me | Theorems.hex_37.hex_cc.Thm_KPathInertiaSylvesterCore_nat_mul_pred_even
-- name    : KPathInertiaSylvesterCore.nat_mul_pred_even
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:22:52.033855+00:00
-- url     : https://prove2.me/theorems/37ccad99-1126-5a31-a580-b4d6ff1f2f95
-- title:
--   Nat mul pred even: Helper: product of two consecutive natural numbers is always even
-- statement:
--   Helper: product of two consecutive natural numbers is always even.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KPathInertiaSylvesterCore.nat_mul_pred_even` from `src/lean/KPathInertiaSylvesterCore.lean` (`ARR-2026-4774FZYGYV8RYR5C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Eigenvalue Inertia, Universal Graham-Pollak Thresholds, and Periodic Sylvester Block-Congruence Decomposition of k-Path Distance Matrices D(P_n^k)", AIRR.SCIENCE record ARR-2026-4774FZYGYV8RYR5C, https://airr.science/papers/ARR-2026-4774FZYGYV8RYR5C/ â€” src/lean/KPathInertiaSylvesterCore.lean#L39-L57

theorem KPathInertiaSylvesterCore.nat_mul_pred_even (m : Nat) : ∃ r : Nat, m * (m - 1) = 2 * r := by sorry
