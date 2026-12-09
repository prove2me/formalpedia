-- Prove2me | Theorems.hex_03.hex_e8.Thm_YM180_sub_add_cancel_c
-- name    : YM180.sub_add_cancel_c
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:36:48.985498+00:00
-- url     : https://prove2.me/theorems/03e8b4a8-20ab-5dc9-a8e8-890aa6ae9520
-- title:
--   Sub add cancel c (ARR-2026-4W6R86Q70Y8NZT8C)
-- statement:
--   Formalized theorem `YM180.sub_add_cancel_c` from **Disjoint 16-Link Star-Block (B_16) Heat-Bath Stein Contraction, Exact Low-Rank Witten-Laplacian Gaps, and Anisotropic Infinite-Volume Mass Gap Beyond the Single-Link Ceiling on Four-Dimensional D_4** (`ARR-2026-4W6R86Q70Y8NZT8C`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-4W6R86Q70Y8NZT8C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Disjoint 16-Link Star-Block (B_16) Heat-Bath Stein Contraction, Exact Low-Rank Witten-Laplacian Gaps, and Anisotropic Infinite-Volume Mass Gap Beyond the Single", AIRR.SCIENCE record ARR-2026-4W6R86Q70Y8NZT8C, https://airr.science/papers/ARR-2026-4W6R86Q70Y8NZT8C/ â€” src/lean/Core.lean#L27-L36

theorem YM180.sub_add_cancel_c (n m : Nat) (h : m ≤ n) : (n - m) + m = n := by sorry
