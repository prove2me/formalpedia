-- Prove2me | Theorems.hex_2a.hex_81.Thm_FrontierF134_cp_lap_dim_balance
-- name    : FrontierF134.cp_lap_dim_balance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:20:25.292927+00:00
-- url     : https://prove2.me/theorems/2a81df7f-9be2-5ef8-9bb2-4f5cac3c0212
-- title:
--   Cp lap dim balance: 2. Cocktail party CP(n) Laplacian rank balance: (n - 1) + 2 + (n - 2) + 1 = 2*n for n >= 2
-- statement:
--   2. Cocktail party CP(n) Laplacian rank balance: (n - 1) + 2 + (n - 2) + 1 = 2*n for n >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF134.cp_lap_dim_balance` from `src/lean/SRGDiameter2SNFCore.lean` (`ARR-2026-4BTGFG2K4080NAPK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Strongly Regular Diameter-2 Families: Four-Operator Solution of Cocktail Party Graphs CP(n), Distance Classification of Johnson J", AIRR.SCIENCE record ARR-2026-4BTGFG2K4080NAPK, https://airr.science/papers/ARR-2026-4BTGFG2K4080NAPK/ â€” src/lean/SRGDiameter2SNFCore.lean#L17-L18

theorem FrontierF134.cp_lap_dim_balance (n : Nat) (hn : 2 ≤ n) :
    (n - 1) + 2 + (n - 2) + 1 = 2 * n := by sorry
