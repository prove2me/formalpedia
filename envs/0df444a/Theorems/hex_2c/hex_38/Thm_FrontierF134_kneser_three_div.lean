-- Prove2me | Theorems.hex_2c.hex_38.Thm_FrontierF134_kneser_three_div
-- name    : FrontierF134.kneser_three_div
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:21:19.625909+00:00
-- url     : https://prove2.me/theorems/2c385868-a0a5-5b3b-b286-b600f5c16dfc
-- title:
--   Kneser three div: 11. Kneser graph KG(n,2) divisibility for n >= 6: 3 | 3*(n - 5)
-- statement:
--   11. Kneser graph KG(n,2) divisibility for n >= 6: 3 | 3*(n - 5).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF134.kneser_three_div` from `src/lean/SRGDiameter2SNFCore.lean` (`ARR-2026-4BTGFG2K4080NAPK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Strongly Regular Diameter-2 Families: Four-Operator Solution of Cocktail Party Graphs CP(n), Distance Classification of Johnson J", AIRR.SCIENCE record ARR-2026-4BTGFG2K4080NAPK, https://airr.science/papers/ARR-2026-4BTGFG2K4080NAPK/ â€” src/lean/SRGDiameter2SNFCore.lean#L75-L76

theorem FrontierF134.kneser_three_div (n : Nat) :
    3 ∣ (3 * (n - 5)) := by sorry
