-- Prove2me | Theorems.hex_2a.hex_13.Thm_FrechetJordanPetzMlsi_thm25_mlsi_equality_characterization
-- name    : FrechetJordanPetzMlsi.thm25_mlsi_equality_characterization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:36:04.815014+00:00
-- url     : https://prove2.me/theorems/2a138a1e-f34c-59ea-9758-fef04bfeb764
-- title:
--   Thm25 mlsi equality characterization: Theorem 25: Exact non-negativity of the quadratic leading term of x - 1 - ln(x) around x = 1,
-- statement:
--   Theorem 25: Exact non-negativity of the quadratic leading term of x - 1 - ln(x) around x = 1,
--       and exact cancellation of ln(N) in I_inf(rho) - gamma * D_inf(rho):
--       For any p > 0, (p - q)^2 >= 0 with equality iff p = q.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrechetJordanPetzMlsi.thm25_mlsi_equality_characterization` from `lean/FrechetJordanPetzMlsi.lean` (`ARR-2026-2D3BHGCZF59WRBFZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Frechet-Jordan Equivariance, the Sharp N=2 vs. N>=3 Entropic Curvature Dichotomy, Petz Monotone-Metric Classification, and Exact N-Dimensional Global ", AIRR.SCIENCE record ARR-2026-2D3BHGCZF59WRBFZ, https://airr.science/papers/ARR-2026-2D3BHGCZF59WRBFZ/ — lean/FrechetJordanPetzMlsi.lean#L302-L318

theorem FrechetJordanPetzMlsi.thm25_mlsi_equality_characterization (p q : Int) :
    (p - q) * (p - q) >= 0 /\ ((p - q) * (p - q) = 0 <-> p = q) := by sorry
