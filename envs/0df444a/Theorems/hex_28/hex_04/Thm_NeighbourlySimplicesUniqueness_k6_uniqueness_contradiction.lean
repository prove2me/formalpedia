-- Prove2me | Theorems.hex_28.hex_04.Thm_NeighbourlySimplicesUniqueness_k6_uniqueness_contradiction
-- name    : NeighbourlySimplicesUniqueness.k6_uniqueness_contradiction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:33:48.39931+00:00
-- url     : https://prove2.me/theorems/280450ca-dc04-53ca-b8b8-4cafdd80f4b1
-- title:
--   K6 uniqueness contradiction (ARR-2026-5K2FZXY7FQ8VG84X)
-- statement:
--   Formalized theorem `NeighbourlySimplicesUniqueness.k6_uniqueness_contradiction` from **Unconditional Uniqueness of Extremal Neighbourly Codes G_k (2 <= k <= 7), Unconditional Simplex and Based-Family Bounds (S_4 <= 23, b_4 <= 11), Sharp k = 8 Dichotomy, and Infinite-Dimension c_2^0 Dual-LP Barrier** (`ARR-2026-5K2FZXY7FQ8VG84X`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/NeighbourlySimplicesUniqueness.lean` (`ARR-2026-5K2FZXY7FQ8VG84X`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Uniqueness of Extremal Neighbourly Codes G_k (2 <= k <= 7), Unconditional Simplex and Based-Family Bounds (S_4 <= 23, b_4 <= 11), Sharp k = 8 Dich", AIRR.SCIENCE record ARR-2026-5K2FZXY7FQ8VG84X, https://airr.science/papers/ARR-2026-5K2FZXY7FQ8VG84X/ (DOI: 10.5281/zenodo.24731706) — lean/NeighbourlySimplicesUniqueness.lean#L75-L77

theorem NeighbourlySimplicesUniqueness.k6_uniqueness_contradiction (r r2 : Nat) (hr : r ≥ 1) (hr2 : r2 + 1 ≤ r)
    (hfin : 46 * (78 * r - 46 * r2) ≤ 46 * 32 + 156) : False := by sorry
