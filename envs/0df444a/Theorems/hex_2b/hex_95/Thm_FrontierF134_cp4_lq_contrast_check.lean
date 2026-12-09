-- Prove2me | Theorems.hex_2b.hex_95.Thm_FrontierF134_cp4_lq_contrast_check
-- name    : FrontierF134.cp4_lq_contrast_check
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:21:31.66592+00:00
-- url     : https://prove2.me/theorems/2b950456-204e-5e6c-9126-681ca48a619d
-- title:
--   Cp4 lq contrast check
-- statement:
--   13. Cocktail party CP(4) signless vs Laplacian determinant contrast: CP(4) Q nz = 3 * 12 * 24^2 * 48 = 995328 vs CP(4) L red nz = 3 * 12 * 48^2 = 82944.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF134.cp4_lq_contrast_check` from `src/lean/SRGDiameter2SNFCore.lean` (`ARR-2026-4BTGFG2K4080NAPK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Strongly Regular Diameter-2 Families: Four-Operator Solution of Cocktail Party Graphs CP(n), Distance Classification of Johnson J", AIRR.SCIENCE record ARR-2026-4BTGFG2K4080NAPK, https://airr.science/papers/ARR-2026-4BTGFG2K4080NAPK/ â€” src/lean/SRGDiameter2SNFCore.lean#L85-L87

theorem FrontierF134.cp4_lq_contrast_check :
    (3 * 12 * 24 * 24 * 48 : Nat) = 995328 ∧ (3 * 12 * 48 * 48 : Nat) = 82944 := by sorry
