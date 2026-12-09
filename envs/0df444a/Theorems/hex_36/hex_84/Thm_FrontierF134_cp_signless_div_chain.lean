-- Prove2me | Theorems.hex_36.hex_84.Thm_FrontierF134_cp_signless_div_chain
-- name    : FrontierF134.cp_signless_div_chain
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:20:31.773557+00:00
-- url     : https://prove2.me/theorems/3684aa1f-d5a9-5867-a540-e474d671fbf7
-- title:
--   Cp signless div chain
-- statement:
--   3. Cocktail party CP(n) signless Laplacian divisibility chain: (n - 1) | 4*(n - 1) | 4*(n - 1)*(n - 2) | 8*(n - 1)*(n - 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF134.cp_signless_div_chain` from `src/lean/SRGDiameter2SNFCore.lean` (`ARR-2026-4BTGFG2K4080NAPK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Strongly Regular Diameter-2 Families: Four-Operator Solution of Cocktail Party Graphs CP(n), Distance Classification of Johnson J", AIRR.SCIENCE record ARR-2026-4BTGFG2K4080NAPK, https://airr.science/papers/ARR-2026-4BTGFG2K4080NAPK/ â€” src/lean/SRGDiameter2SNFCore.lean#L22-L32

theorem FrontierF134.cp_signless_div_chain (n : Nat) :
    (n - 1) ∣ (4 * (n - 1)) ∧
    (4 * (n - 1)) ∣ (4 * (n - 1) * (n - 2)) ∧
    (4 * (n - 1) * (n - 2)) ∣ (8 * (n - 1) * (n - 2)) := by sorry
