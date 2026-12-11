-- Prove2me | Theorems.hex_05.hex_6f.Thm_CptpJordanHealingGoldilocksMlsi_thm23_n_ge_4_slice_gap_positive
-- name    : CptpJordanHealingGoldilocksMlsi.thm23_n_ge_4_slice_gap_positive
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:59:05.382305+00:00
-- url     : https://prove2.me/theorems/056f748b-59c1-5c85-9c97-b98c619bb2ae
-- title:
--   Thm23 n ge 4 slice gap positive: Theorem 23: Strict Separation Margin on the Penalty-Free Orthogonal Slice for All N >= 4:
-- statement:
--   Theorem 23: Strict Separation Margin on the Penalty-Free Orthogonal Slice for All N >= 4:
--       for eta = e/q < 1 and c_rev(N-1) = c/d < 1, alpha_loc - alpha_slice = (1-eta)*(1-c_rev)/2 > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CptpJordanHealingGoldilocksMlsi.thm23_n_ge_4_slice_gap_positive` from `lean/CptpJordanHealingGoldilocksMlsi.lean` (`ARR-2026-3DZBMDE76W9P1ADE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact CPTP Jordan-Anomaly Cancellation, Second-Order Frechet-Petz Affine Curvature with Rational Goldilocks Metric Inversion, and the Exact N=2/N=3/N>=4 Mixed-T", AIRR.SCIENCE record ARR-2026-3DZBMDE76W9P1ADE, https://airr.science/papers/ARR-2026-3DZBMDE76W9P1ADE/ — lean/CptpJordanHealingGoldilocksMlsi.lean#L286-L291

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem CptpJordanHealingGoldilocksMlsi.thm23_n_ge_4_slice_gap_positive (e q c d : Int)
    (he : e < q) (hc : c < d) :
    (q - e) * (d - c) > 0 := by sorry
