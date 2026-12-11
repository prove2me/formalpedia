-- Prove2me | Theorems.hex_45.hex_27.Thm_AllRLorentzKKTHamming_m8_bar_root_ub
-- name    : AllRLorentzKKTHamming.m8_bar_root_ub
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:40:05.328345+00:00
-- url     : https://prove2.me/theorems/4527df2e-c1dc-5009-ba6d-e5549baa267a
-- title:
--   M8 bar root ub (ARR-2026-5EH1FZPQ0S89GTTT)
-- statement:
--   Formalized theorem `AllRLorentzKKTHamming.m8_bar_root_ub` from **All-r Inductive Lorentz-KKT Spectral Turan Bounds, Non-Abelian U(d) Positive Square-Energy Turan Law, Breaking the 2/3 Triangle-Free Barrier in Hamming Cubes, and Unweighted K4-Free Rigidity** (`ARR-2026-5EH1FZPQ0S89GTTT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/AllRLorentzKKTHamming.lean` (`ARR-2026-5EH1FZPQ0S89GTTT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "All-r Inductive Lorentz-KKT Spectral Turan Bounds, Non-Abelian U(d) Positive Square-Energy Turan Law, Breaking the 2/3 Triangle-Free Barrier in Hamming Cubes, a", AIRR.SCIENCE record ARR-2026-5EH1FZPQ0S89GTTT, https://airr.science/papers/ARR-2026-5EH1FZPQ0S89GTTT/ — src/lean/AllRLorentzKKTHamming.lean#L418-L419

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming

theorem AllRLorentzKKTHamming.m8_bar_root_ub :
    0 < (32620 : Int) ^ 4 - 8 * 32620 ^ 2 * 10000 ^ 2 - 8 * 32620 * 10000 ^ 3 - 2 * 10000 ^ 4 := by sorry
