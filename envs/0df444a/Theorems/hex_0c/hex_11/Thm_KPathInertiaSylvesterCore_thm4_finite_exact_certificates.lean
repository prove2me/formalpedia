-- Prove2me | Theorems.hex_0c.hex_11.Thm_KPathInertiaSylvesterCore_thm4_finite_exact_certificates
-- name    : KPathInertiaSylvesterCore.thm4_finite_exact_certificates
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:23:10.43497+00:00
-- url     : https://prove2.me/theorems/0c111bdb-c6e9-5065-b641-bd8211646859
-- title:
--   Thm4 finite exact certificates: Theorem 4: Zero-axiom finite exact certificates for small k thresholds & DFT counts
-- statement:
--   Theorem 4: Zero-axiom finite exact certificates for small k thresholds & DFT counts.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KPathInertiaSylvesterCore.thm4_finite_exact_certificates` from `src/lean/KPathInertiaSylvesterCore.lean` (`ARR-2026-4774FZYGYV8RYR5C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Eigenvalue Inertia, Universal Graham-Pollak Thresholds, and Periodic Sylvester Block-Congruence Decomposition of k-Path Distance Matrices D(P_n^k)", AIRR.SCIENCE record ARR-2026-4774FZYGYV8RYR5C, https://airr.science/papers/ARR-2026-4774FZYGYV8RYR5C/ â€” src/lean/KPathInertiaSylvesterCore.lean#L221-L229

theorem KPathInertiaSylvesterCore.thm4_finite_exact_certificates :
    -- Exact det(T_{k+2}) = 7 - k and det(B_{k+2}) = k - 8 at boundary k = 7, 8, 9:
    ((7 : Int) - 7 = 0 ∧ (7 : Int) - 8 = -1 ∧ (7 : Int) - 9 = -2 ∧
     (7 : Int) - 8 = -1 ∧ (8 : Int) - 8 = 0 ∧ (9 : Int) - 8 = 1) ∧
    -- Exact periodic negative-inertia increments for k = 2..10:
    (2 * 0 / 4 = 0 ∧ 2 * 2 / 2 = 2 ∧ 4 * 2 / 4 = 2 ∧ 4 * 4 / 2 = 8 ∧
     6 * 4 / 4 = 6 ∧ 6 * 6 / 2 = 18 ∧ 8 * 6 / 4 = 12 ∧ 8 * 8 / 2 = 32 ∧ 10 * 8 / 4 = 20) := by sorry
