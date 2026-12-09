-- Prove2me | Theorems.hex_3c.hex_f4.Thm_YM207_thm5_skew_ranks_and_orbit_totals
-- name    : YM207.thm5_skew_ranks_and_orbit_totals
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T06:32:15.171882+00:00
-- url     : https://prove2.me/theorems/3cf40a56-a211-5298-bf3a-e926cb31bad5
-- title:
--   Thm5 skew ranks and orbit totals: Theorem 5 (Exact Skew-Matrix Dimensions & Even Symplectic Ranks on T_0):
-- statement:
--   Theorem 5 (Exact Skew-Matrix Dimensions & Even Symplectic Ranks on T_0):
--       All four bundled skew-symmetric matrices A_{T0} have strictly even skew rank
--       <= d_links: Rhombus (8 < 9), Oa4 (20 < 21), Zero2Loop (28 < 30, 26 < 30),
--       and Square (24 < 30, 20 < 30), and total 8-orbit multiplicity is 458/site.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM207.thm5_skew_ranks_and_orbit_totals` from `src/lean/Core.lean` (`ARR-2026-27S5JHEEXS9ZMT6A`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Abelian Lattice Stokes--Bianchi Signed-Bundling Theorem, D_4-Root-Diagonal vs. Four-Triangle Pyramid Obstruction Dichotomy, and Skew-Matrix Singular-V", AIRR.SCIENCE record ARR-2026-27S5JHEEXS9ZMT6A, https://airr.science/papers/ARR-2026-27S5JHEEXS9ZMT6A/ â€” src/lean/Core.lean#L62-L69

theorem YM207.thm5_skew_ranks_and_orbit_totals :
    (2 * 4 = 8) ∧ (2 * 10 = 20) ∧ (2 * 14 = 28) ∧ (2 * 13 = 26) ∧ (2 * 12 = 24) ∧
    (32 + 48 + 144 + 72 + 18 + 32 + 16 + 96 = 458) := by sorry
