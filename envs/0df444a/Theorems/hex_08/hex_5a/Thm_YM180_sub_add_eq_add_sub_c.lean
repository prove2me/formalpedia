-- Prove2me | Theorems.hex_08.hex_5a.Thm_YM180_sub_add_eq_add_sub_c
-- name    : YM180.sub_add_eq_add_sub_c
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:37:06.763736+00:00
-- url     : https://prove2.me/theorems/085a9f0c-da01-52af-a3cd-ec1635d674bb
-- title:
--   Sub add eq add sub c (ARR-2026-4W6R86Q70Y8NZT8C)
-- statement:
--   Formalized theorem `YM180.sub_add_eq_add_sub_c` from **Disjoint 16-Link Star-Block (B_16) Heat-Bath Stein Contraction, Exact Low-Rank Witten-Laplacian Gaps, and Anisotropic Infinite-Volume Mass Gap Beyond the Single-Link Ceiling on Four-Dimensional D_4** (`ARR-2026-4W6R86Q70Y8NZT8C`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-4W6R86Q70Y8NZT8C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Disjoint 16-Link Star-Block (B_16) Heat-Bath Stein Contraction, Exact Low-Rank Witten-Laplacian Gaps, and Anisotropic Infinite-Volume Mass Gap Beyond the Single", AIRR.SCIENCE record ARR-2026-4W6R86Q70Y8NZT8C, https://airr.science/papers/ARR-2026-4W6R86Q70Y8NZT8C/ â€” src/lean/Core.lean#L88-L97

theorem YM180.sub_add_eq_add_sub_c {a b c : Nat} (h : c ≤ a) : (a - c) + b = (a + b) - c := by sorry
