-- Prove2me | Theorems.hex_01.hex_55.Thm_NeighbourlySimplicesUniqueness_dual_lp_master_with_c20
-- name    : NeighbourlySimplicesUniqueness.dual_lp_master_with_c20
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:34:05.991471+00:00
-- url     : https://prove2.me/theorems/01551014-45d1-559e-99f8-e4c7bffe6945
-- title:
--   Dual lp master with c20: **Theorem 4(a) (Exact Dual-LP `3/4` Collapse with Explicit `c_2^0` Term):**
-- statement:
--   **Theorem 4(a) (Exact Dual-LP `3/4` Collapse with Explicit `c_2^0` Term):**
--       Cleared by `15` in `C1`, combining `5*(C1/15) + C23 + 4*C4 + 4*C7 + 2*C8` yields:
--         `8*n + 60*r - 36*r2 <= 24*Delta + 4*c20 + 5*pen12` (here written cleared by 3:
--         `24*n + 180*r - 108*r2 <= 72*Delta + 12*c20 + pen15`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NeighbourlySimplicesUniqueness.dual_lp_master_with_c20` from `lean/NeighbourlySimplicesUniqueness.lean` (`ARR-2026-5K2FZXY7FQ8VG84X`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Uniqueness of Extremal Neighbourly Codes G_k (2 <= k <= 7), Unconditional Simplex and Based-Family Bounds (S_4 <= 23, b_4 <= 11), Sharp k = 8 Dich", AIRR.SCIENCE record ARR-2026-5K2FZXY7FQ8VG84X, https://airr.science/papers/ARR-2026-5K2FZXY7FQ8VG84X/ (DOI: 10.5281/zenodo.24731706) — lean/NeighbourlySimplicesUniqueness.lean#L95-L111

theorem NeighbourlySimplicesUniqueness.dual_lp_master_with_c20
    (m t e H b z Ep m2 rho sigma sigma_m Jtot cmark c2_2 c20 r r2 n Delta pen15 : Int)
    (hH : H ≥ 0) (hz : z ≥ 0) (hm2 : m2 ≥ 0) (hrho : rho ≥ 0)
    (hsig : sigma ≥ 0) (hsigm : sigma_m ≥ 0) (hJ : Jtot ≥ 0)
    (hn : n = 2 * m + 3 * t + 2 * e + H + b + z)
    (hD : 2 * Delta = 2 * m + 2 * t + m2 + 2 * Ep)
    (hC1 : 15 * b + 90 * z + 15 * e + 25 * H + 10 * rho + 12 * sigma + 12 * sigma_m + 5 * Jtot + 180 * r ≤ 30 * m + pen15)
    (hC23 : 3 * b + e + H + 2 * m ≤ rho + sigma + sigma_m + Jtot + 4 * cmark + 4 * c2_2 + 4 * c20 + 16 * r2)
    (hC4 : c2_2 ≤ m2)
    (hC7 : e ≤ Ep + 2 * r2)
    (hC8 : 3 * e + 2 * cmark ≤ 10 * Ep + 6 * r2) :
    24 * n + 180 * r - 108 * r2 ≤ 72 * Delta + 12 * c20 + pen15 := by sorry
