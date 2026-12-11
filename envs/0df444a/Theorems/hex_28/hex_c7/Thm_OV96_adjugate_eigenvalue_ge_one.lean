-- Prove2me | Theorems.hex_28.hex_c7.Thm_OV96_adjugate_eigenvalue_ge_one
-- name    : OV96.adjugate_eigenvalue_ge_one
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:13:23.521313+00:00
-- url     : https://prove2.me/theorems/28c7b344-2652-5d77-a20b-5eb765bb2d38
-- title:
--   Adjugate eigenvalue ge one (ARR-2026-5VQKAX70R19A8TP6)
-- statement:
--   Formalized theorem `OV96.adjugate_eigenvalue_ge_one` from **Master Compound-Adjugate Loewner Positivity, Exact 2(n-1)/n Sharp All-n Two-Column and Hook Immanant Dominance via Hermitian Effective Resistance, and Unconditional Top Hermite-Biehler Positivity** (`ARR-2026-5VQKAX70R19A8TP6`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV96CompoundAdjugateResistanceImmanant.lean` (`ARR-2026-5VQKAX70R19A8TP6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Master Compound-Adjugate Loewner Positivity, Exact 2(n-1)/n Sharp All-n Two-Column and Hook Immanant Dominance via Hermitian Effective Resistance, and Unconditi", AIRR.SCIENCE record ARR-2026-5VQKAX70R19A8TP6, https://airr.science/papers/ARR-2026-5VQKAX70R19A8TP6/ — lean/OV96CompoundAdjugateResistanceImmanant.lean#L63-L65

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6

open OV96

theorem OV96.adjugate_eigenvalue_ge_one (k : Nat) (xs : List Int) (h : allGeOne xs) :
    1 ≤ prodList (eraseAt k xs) := by sorry
