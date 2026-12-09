-- Prove2me | Theorems.hex_18.hex_86.Thm_FrontierF134_diam2_offdiag_complement
-- name    : FrontierF134.diam2_offdiag_complement
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:21:25.706714+00:00
-- url     : https://prove2.me/theorems/1886f526-dba7-581f-9cd3-4143c64101ca
-- title:
--   Diam2 offdiag complement
-- statement:
--   12. Diameter-2 complement distance-adjacency linear identity: D = 2*(J - I) - A maps off-diagonal A[i,j]=a to D[i,j] = 2 - a.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF134.diam2_offdiag_complement` from `src/lean/SRGDiameter2SNFCore.lean` (`ARR-2026-4BTGFG2K4080NAPK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Strongly Regular Diameter-2 Families: Four-Operator Solution of Cocktail Party Graphs CP(n), Distance Classification of Johnson J", AIRR.SCIENCE record ARR-2026-4BTGFG2K4080NAPK, https://airr.science/papers/ARR-2026-4BTGFG2K4080NAPK/ â€” src/lean/SRGDiameter2SNFCore.lean#L79-L81

theorem FrontierF134.diam2_offdiag_complement (a : Int) (ha : a = 0 ∨ a = 1) :
    (a = 0 → 2 - a = 2) ∧ (a = 1 → 2 - a = 1) := by sorry
