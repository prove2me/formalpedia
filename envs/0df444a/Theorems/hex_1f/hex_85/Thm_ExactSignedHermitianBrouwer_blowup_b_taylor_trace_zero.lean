-- Prove2me | Theorems.hex_1f.hex_85.Thm_ExactSignedHermitianBrouwer_blowup_b_taylor_trace_zero
-- name    : ExactSignedHermitianBrouwer.blowup_b_taylor_trace_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:04:04.335918+00:00
-- url     : https://prove2.me/theorems/1f85a61f-7869-5d57-a9d4-0ffb283e9994
-- title:
--   Blowup b taylor trace zero: Trace-zero spectral balance for the `b`-blowup `Gamma_q^(b)` of Taylor's
-- statement:
--   Trace-zero spectral balance for the `b`-blowup `Gamma_q^(b)` of Taylor's
--       unitary regular two-graph `Gamma_q` (`n_q = q^3 + 1`, `r_q = q^2 - q + 1`,
--       `k_q = q * r_q`, `N_b = b * n_q`). Its Seidel matrix
--       `S^(b) = S_q (x) J_b + I_{n_q} (x) (J_b - I_b)` has exact eigenvalues:
--         * `+(b q^2 + b - 1)` with multiplicity `r_q`,
--         * `-(b q - b + 1)` with multiplicity `k_q`,
--         * `-1` with multiplicity `(b - 1) n_q`.
--       This theorem verifies exact `tr(S^(b)) = 0` over `Int` for all `q, b`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExactSignedHermitianBrouwer.blowup_b_taylor_trace_zero` from `src/lean/ExactSignedHermitianBrouwerCore.lean` (`ARR-2026-5KKKR2GY2E9MZT2S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact Universal Signed and Hermitian Brouwer Constant 3/2^(7/3)", AIRR.SCIENCE record ARR-2026-5KKKR2GY2E9MZT2S, https://airr.science/papers/ARR-2026-5KKKR2GY2E9MZT2S/ (DOI: 10.5281/zenodo.24731141) — src/lean/ExactSignedHermitianBrouwerCore.lean#L251-L319

theorem ExactSignedHermitianBrouwer.blowup_b_taylor_trace_zero (q b : Int) :
    let r_q := q * q - q + 1
    let k_q := q * r_q
    let n_q := q * q * q + 1
    r_q * (b * q * q + b - 1) = k_q * (b * q - b + 1) + (b - 1) * n_q := by sorry
