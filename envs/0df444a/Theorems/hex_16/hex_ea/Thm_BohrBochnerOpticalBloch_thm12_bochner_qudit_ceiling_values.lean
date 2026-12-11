-- Prove2me | Theorems.hex_16.hex_ea.Thm_BohrBochnerOpticalBloch_thm12_bochner_qudit_ceiling_values
-- name    : BohrBochnerOpticalBloch.thm12_bochner_qudit_ceiling_values
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:34:51.722362+00:00
-- url     : https://prove2.me/theorems/16eaedb4-ebb0-5ba7-b5d9-2c0a6c8da500
-- title:
--   Thm12 bochner qudit ceiling values: Theorem 12: Exact Golomb/anharmonic Bohr ceiling values 2*b_max(N) = N*(N-1)
-- statement:
--   Theorem 12: Exact Golomb/anharmonic Bohr ceiling values 2*b_max(N) = N*(N-1)
--       strictly beat N^2 - 2 at N = 3 (6 < 7), N = 4 (12 < 14), N = 5 (20 < 23).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BohrBochnerOpticalBloch.thm12_bochner_qudit_ceiling_values` from `lean/BohrBochnerOpticalBlochCurvature.lean` (`ARR-2026-7DPYW2H7K49S9RB2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal N-Fold Factorization, the Dual Bohr-Bochner Chiral Rectification Law, Driven Optical Bloch Curvature, and Goldilocks Over-Dephasing Windows for Non-De", AIRR.SCIENCE record ARR-2026-7DPYW2H7K49S9RB2, https://airr.science/papers/ARR-2026-7DPYW2H7K49S9RB2/ — lean/BohrBochnerOpticalBlochCurvature.lean#L135-L141

theorem BohrBochnerOpticalBloch.thm12_bochner_qudit_ceiling_values :
    (3 * (3 - 1) = (6 : Int)) /\ (6 < 3 * 3 - 2) /\
    (4 * (4 - 1) = (12 : Int)) /\ (12 < 4 * 4 - 2) /\
    (5 * (5 - 1) = (20 : Int)) /\ (20 < 5 * 5 - 2) := by sorry
