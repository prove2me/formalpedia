-- Prove2me | Theorems.hex_38.hex_7f.Thm_OV96_cauchy_schwarz_list
-- name    : OV96.cauchy_schwarz_list
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:14:11.455148+00:00
-- url     : https://prove2.me/theorems/387f651f-d55f-5bd2-b338-e19c62d3bf77
-- title:
--   Cauchy schwarz list (ARR-2026-5VQKAX70R19A8TP6)
-- statement:
--   Formalized theorem `OV96.cauchy_schwarz_list` from **Master Compound-Adjugate Loewner Positivity, Exact 2(n-1)/n Sharp All-n Two-Column and Hook Immanant Dominance via Hermitian Effective Resistance, and Unconditional Top Hermite-Biehler Positivity** (`ARR-2026-5VQKAX70R19A8TP6`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV96CompoundAdjugateResistanceImmanant.lean` (`ARR-2026-5VQKAX70R19A8TP6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Master Compound-Adjugate Loewner Positivity, Exact 2(n-1)/n Sharp All-n Two-Column and Hook Immanant Dominance via Hermitian Effective Resistance, and Unconditi", AIRR.SCIENCE record ARR-2026-5VQKAX70R19A8TP6, https://airr.science/papers/ARR-2026-5VQKAX70R19A8TP6/ — lean/OV96CompoundAdjugateResistanceImmanant.lean#L190-L198

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6

open OV96

theorem OV96.cauchy_schwarz_list (xs : List (Int × Int)) :
    (sumDot xs) * (sumDot xs) ≤ (sumSqFst xs) * (sumSqSnd xs) := by sorry
