-- Prove2me | Theorems.hex_39.hex_33.Thm_YM180_mul_sub_c
-- name    : YM180.mul_sub_c
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:37:30.373226+00:00
-- url     : https://prove2.me/theorems/3933d458-94c0-53a5-9b5e-b75df9a8c672
-- title:
--   Mul sub c (ARR-2026-4W6R86Q70Y8NZT8C)
-- statement:
--   Formalized theorem `YM180.mul_sub_c` from **Disjoint 16-Link Star-Block (B_16) Heat-Bath Stein Contraction, Exact Low-Rank Witten-Laplacian Gaps, and Anisotropic Infinite-Volume Mass Gap Beyond the Single-Link Ceiling on Four-Dimensional D_4** (`ARR-2026-4W6R86Q70Y8NZT8C`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-4W6R86Q70Y8NZT8C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Disjoint 16-Link Star-Block (B_16) Heat-Bath Stein Contraction, Exact Low-Rank Witten-Laplacian Gaps, and Anisotropic Infinite-Volume Mass Gap Beyond the Single", AIRR.SCIENCE record ARR-2026-4W6R86Q70Y8NZT8C, https://airr.science/papers/ARR-2026-4W6R86Q70Y8NZT8C/ â€” src/lean/Core.lean#L38-L39

theorem YM180.mul_sub_c (c n m : Nat) (h : m ≤ n) : c * (n - m) + c * m = c * n := by sorry
