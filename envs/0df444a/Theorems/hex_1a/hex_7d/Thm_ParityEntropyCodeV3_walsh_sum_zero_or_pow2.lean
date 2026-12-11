-- Prove2me | Theorems.hex_1a.hex_7d.Thm_ParityEntropyCodeV3_walsh_sum_zero_or_pow2
-- name    : ParityEntropyCodeV3.walsh_sum_zero_or_pow2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:54:10.39442+00:00
-- url     : https://prove2.me/theorems/1a7df960-b0dd-569c-b30b-f8ce2c23868a
-- title:
--   Walsh sum zero or pow2 (ARR-2026-5HRC3PS9HZ9WDAA5)
-- statement:
--   Formalized theorem `ParityEntropyCodeV3.walsh_sum_zero_or_pow2` from **Exact Spectral, Entropic, and Linear-Code Tensorization Theory for Parity-Perturbed Boolean Laws: Strict Entropy-LSI Separation and Marginal Obstructions** (`ARR-2026-5HRC3PS9HZ9WDAA5`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ParityEntropyCodeV3.lean` (`ARR-2026-5HRC3PS9HZ9WDAA5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Spectral, Entropic, and Linear-Code Tensorization Theory for Parity-Perturbed Boolean Laws: Strict Entropy-LSI Separation and Marginal Obstructions", AIRR.SCIENCE record ARR-2026-5HRC3PS9HZ9WDAA5, https://airr.science/papers/ARR-2026-5HRC3PS9HZ9WDAA5/ (DOI: 10.5281/zenodo.24659604) — src/lean/ParityEntropyCodeV3.lean#L309-L363

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem ParityEntropyCodeV3.walsh_sum_zero_or_pow2 (n U : Nat) (hU : U < 2 ^ n) :
    sumRange (2 ^ n) (fun x => walsh n U x) = if U == 0 then ((2 ^ n : Nat) : Int) else 0 := by sorry
