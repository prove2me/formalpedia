-- Prove2me | Theorems.hex_01.hex_1a.Thm_OV96_choose_symm
-- name    : OV96.choose_symm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:13:46.777873+00:00
-- url     : https://prove2.me/theorems/011aa415-08d7-52c3-b529-d3a375b6f861
-- title:
--   Choose symm (ARR-2026-5VQKAX70R19A8TP6)
-- statement:
--   Formalized theorem `OV96.choose_symm` from **Master Compound-Adjugate Loewner Positivity, Exact 2(n-1)/n Sharp All-n Two-Column and Hook Immanant Dominance via Hermitian Effective Resistance, and Unconditional Top Hermite-Biehler Positivity** (`ARR-2026-5VQKAX70R19A8TP6`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV96CompoundAdjugateResistanceImmanant.lean` (`ARR-2026-5VQKAX70R19A8TP6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Master Compound-Adjugate Loewner Positivity, Exact 2(n-1)/n Sharp All-n Two-Column and Hook Immanant Dominance via Hermitian Effective Resistance, and Unconditi", AIRR.SCIENCE record ARR-2026-5VQKAX70R19A8TP6, https://airr.science/papers/ARR-2026-5VQKAX70R19A8TP6/ — lean/OV96CompoundAdjugateResistanceImmanant.lean#L237-L260

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6

open OV96

theorem OV96.choose_symm (n k : Nat) (hk : k ≤ n) : choose n k = choose n (n - k) := by sorry
