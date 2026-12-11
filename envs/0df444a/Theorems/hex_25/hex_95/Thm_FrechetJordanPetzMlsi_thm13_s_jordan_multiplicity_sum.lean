-- Prove2me | Theorems.hex_25.hex_95.Thm_FrechetJordanPetzMlsi_thm13_s_jordan_multiplicity_sum
-- name    : FrechetJordanPetzMlsi.thm13_s_jordan_multiplicity_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:34:06.871218+00:00
-- url     : https://prove2.me/theorems/2595d61b-4a98-58cd-ae84-716eebe86d5b
-- title:
--   Thm13 s jordan multiplicity sum: Theorem 13: Exact multiplicity accounting of spec(S_Jordan) for all N >= 3:
-- statement:
--   Theorem 13: Exact multiplicity accounting of spec(S_Jordan) for all N >= 3:
--       2 extremal modes (+- sqrt(N-2)/2) + 4*(N-2) bulk modes (+- N/sqrt(8(N+2)))
--       + (N^2 - 4N + 5) zero modes = N^2 - 1 = dim(H_0), with zero multiplicity (N-2)^2 + 1 >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrechetJordanPetzMlsi.thm13_s_jordan_multiplicity_sum` from `lean/FrechetJordanPetzMlsi.lean` (`ARR-2026-2D3BHGCZF59WRBFZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Frechet-Jordan Equivariance, the Sharp N=2 vs. N>=3 Entropic Curvature Dichotomy, Petz Monotone-Metric Classification, and Exact N-Dimensional Global ", AIRR.SCIENCE record ARR-2026-2D3BHGCZF59WRBFZ, https://airr.science/papers/ARR-2026-2D3BHGCZF59WRBFZ/ — lean/FrechetJordanPetzMlsi.lean#L155-L164

theorem FrechetJordanPetzMlsi.thm13_s_jordan_multiplicity_sum (N : Int) (hN : N >= 3) :
    2 + 4 * (N - 2) + (N * N - 4 * N + 5) = N * N - 1 /\
    N * N - 4 * N + 5 = (N - 2) * (N - 2) + 1 /\
    (N - 2) * (N - 2) + 1 >= 2 := by sorry
