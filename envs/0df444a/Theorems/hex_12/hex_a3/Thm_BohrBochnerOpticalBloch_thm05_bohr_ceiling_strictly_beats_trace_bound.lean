-- Prove2me | Theorems.hex_12.hex_a3.Thm_BohrBochnerOpticalBloch_thm05_bohr_ceiling_strictly_beats_trace_bound
-- name    : BohrBochnerOpticalBloch.thm05_bohr_ceiling_strictly_beats_trace_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:34:16.498435+00:00
-- url     : https://prove2.me/theorems/12a3a8e7-a3d5-5789-baf5-855412636141
-- title:
--   Thm05 bohr ceiling strictly beats trace bound: Theorem 5: Strict superiority of the Bohr-spectrum global ceiling N*(N-1)
-- statement:
--   Theorem 5: Strict superiority of the Bohr-spectrum global ceiling N*(N-1)
--       over the naive traceless dimension bound N^2 - 2 for every N >= 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BohrBochnerOpticalBloch.thm05_bohr_ceiling_strictly_beats_trace_bound` from `lean/BohrBochnerOpticalBlochCurvature.lean` (`ARR-2026-7DPYW2H7K49S9RB2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal N-Fold Factorization, the Dual Bohr-Bochner Chiral Rectification Law, Driven Optical Bloch Curvature, and Goldilocks Over-Dephasing Windows for Non-De", AIRR.SCIENCE record ARR-2026-7DPYW2H7K49S9RB2, https://airr.science/papers/ARR-2026-7DPYW2H7K49S9RB2/ — lean/BohrBochnerOpticalBlochCurvature.lean#L64-L69

theorem BohrBochnerOpticalBloch.thm05_bohr_ceiling_strictly_beats_trace_bound (N : Int) (hN : 3 <= N) :
    N * (N - 1) < N * N - 2 := by sorry
