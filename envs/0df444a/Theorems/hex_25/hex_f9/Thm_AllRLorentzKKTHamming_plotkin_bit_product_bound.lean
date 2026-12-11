-- Prove2me | Theorems.hex_25.hex_f9.Thm_AllRLorentzKKTHamming_plotkin_bit_product_bound
-- name    : AllRLorentzKKTHamming.plotkin_bit_product_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:40:53.963789+00:00
-- url     : https://prove2.me/theorems/25f936c3-f2b6-5a4b-9095-cb447a189d54
-- title:
--   Plotkin bit product bound: Exact Plotkin coordinate contribution bound for 2*t+1 bits:
-- statement:
--   Exact Plotkin coordinate contribution bound for 2*t+1 bits:
--       If a bits are 0 and b bits are 1 with a + b = 2*t + 1, then a * b <= t * (t + 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AllRLorentzKKTHamming.plotkin_bit_product_bound` from `src/lean/AllRLorentzKKTHamming.lean` (`ARR-2026-5EH1FZPQ0S89GTTT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "All-r Inductive Lorentz-KKT Spectral Turan Bounds, Non-Abelian U(d) Positive Square-Energy Turan Law, Breaking the 2/3 Triangle-Free Barrier in Hamming Cubes, a", AIRR.SCIENCE record ARR-2026-5EH1FZPQ0S89GTTT, https://airr.science/papers/ARR-2026-5EH1FZPQ0S89GTTT/ — src/lean/AllRLorentzKKTHamming.lean#L340-L364

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming

theorem AllRLorentzKKTHamming.plotkin_bit_product_bound (t a b : Int) (hab : a + b = 2 * t + 1) :
    4 * (a * b) ≤ 4 * (t * (t + 1)) := by sorry
