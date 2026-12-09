-- Prove2me | Theorems.hex_1b.hex_03.Thm_YM180_lt_sub_of_add_lt_c
-- name    : YM180.lt_sub_of_add_lt_c
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:37:12.229928+00:00
-- url     : https://prove2.me/theorems/1b0345d5-6613-5254-8e1c-4c171668f49d
-- title:
--   Lt sub of add lt c (ARR-2026-4W6R86Q70Y8NZT8C)
-- statement:
--   Formalized theorem `YM180.lt_sub_of_add_lt_c` from **Disjoint 16-Link Star-Block (B_16) Heat-Bath Stein Contraction, Exact Low-Rank Witten-Laplacian Gaps, and Anisotropic Infinite-Volume Mass Gap Beyond the Single-Link Ceiling on Four-Dimensional D_4** (`ARR-2026-4W6R86Q70Y8NZT8C`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-4W6R86Q70Y8NZT8C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Disjoint 16-Link Star-Block (B_16) Heat-Bath Stein Contraction, Exact Low-Rank Witten-Laplacian Gaps, and Anisotropic Infinite-Volume Mass Gap Beyond the Single", AIRR.SCIENCE record ARR-2026-4W6R86Q70Y8NZT8C, https://airr.science/papers/ARR-2026-4W6R86Q70Y8NZT8C/ â€” src/lean/Core.lean#L99-L113

theorem YM180.lt_sub_of_add_lt_c {a b c : Nat} (h : a + c < b) : a < b - c := by sorry
