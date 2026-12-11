-- Prove2me | Theorems.hex_3b.hex_94.Thm_OV96_sumSqFst_nonneg
-- name    : OV96.sumSqFst_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:13:28.975013+00:00
-- url     : https://prove2.me/theorems/3b94dc7d-cdc2-518e-939b-70e90a3a3aa6
-- title:
--   Sum Sq Fst nonneg (ARR-2026-5VQKAX70R19A8TP6)
-- statement:
--   Formalized theorem `OV96.sumSqFst_nonneg` from **Master Compound-Adjugate Loewner Positivity, Exact 2(n-1)/n Sharp All-n Two-Column and Hook Immanant Dominance via Hermitian Effective Resistance, and Unconditional Top Hermite-Biehler Positivity** (`ARR-2026-5VQKAX70R19A8TP6`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV96CompoundAdjugateResistanceImmanant.lean` (`ARR-2026-5VQKAX70R19A8TP6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Master Compound-Adjugate Loewner Positivity, Exact 2(n-1)/n Sharp All-n Two-Column and Hook Immanant Dominance via Hermitian Effective Resistance, and Unconditi", AIRR.SCIENCE record ARR-2026-5VQKAX70R19A8TP6, https://airr.science/papers/ARR-2026-5VQKAX70R19A8TP6/ — lean/OV96CompoundAdjugateResistanceImmanant.lean#L81-L88

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6

open OV96

theorem OV96.sumSqFst_nonneg (xs : List (Int × Int)) : 0 ≤ sumSqFst xs := by sorry
