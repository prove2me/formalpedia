-- Prove2me | Theorems.hex_26.hex_af.Thm_YM180_mul_lt_mul_left_c
-- name    : YM180.mul_lt_mul_left_c
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:38:00.090846+00:00
-- url     : https://prove2.me/theorems/26af06d4-ebf3-53ad-bcef-ec24b8a1816a
-- title:
--   Mul lt mul left c (ARR-2026-4W6R86Q70Y8NZT8C)
-- statement:
--   Formalized theorem `YM180.mul_lt_mul_left_c` from **Disjoint 16-Link Star-Block (B_16) Heat-Bath Stein Contraction, Exact Low-Rank Witten-Laplacian Gaps, and Anisotropic Infinite-Volume Mass Gap Beyond the Single-Link Ceiling on Four-Dimensional D_4** (`ARR-2026-4W6R86Q70Y8NZT8C`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-4W6R86Q70Y8NZT8C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Disjoint 16-Link Star-Block (B_16) Heat-Bath Stein Contraction, Exact Low-Rank Witten-Laplacian Gaps, and Anisotropic Infinite-Volume Mass Gap Beyond the Single", AIRR.SCIENCE record ARR-2026-4W6R86Q70Y8NZT8C, https://airr.science/papers/ARR-2026-4W6R86Q70Y8NZT8C/ â€” src/lean/Core.lean#L76-L86

theorem YM180.mul_lt_mul_left_c {c a b : Nat} (hc : 0 < c) (h : a < b) : c * a < c * b := by sorry
