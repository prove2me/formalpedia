-- Prove2me | Theorems.hex_43.hex_f8.Thm_ParityEntropyCodeV3_bit_eq_one_iff_testBit
-- name    : ParityEntropyCodeV3.bit_eq_one_iff_testBit
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:52:17.248334+00:00
-- url     : https://prove2.me/theorems/43f85189-e052-59d6-95dc-ce67f90914b4
-- title:
--   Bit eq one iff test Bit (ARR-2026-5HRC3PS9HZ9WDAA5)
-- statement:
--   Formalized theorem `ParityEntropyCodeV3.bit_eq_one_iff_testBit` from **Exact Spectral, Entropic, and Linear-Code Tensorization Theory for Parity-Perturbed Boolean Laws: Strict Entropy-LSI Separation and Marginal Obstructions** (`ARR-2026-5HRC3PS9HZ9WDAA5`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ParityEntropyCodeV3.lean` (`ARR-2026-5HRC3PS9HZ9WDAA5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Spectral, Entropic, and Linear-Code Tensorization Theory for Parity-Perturbed Boolean Laws: Strict Entropy-LSI Separation and Marginal Obstructions", AIRR.SCIENCE record ARR-2026-5HRC3PS9HZ9WDAA5, https://airr.science/papers/ARR-2026-5HRC3PS9HZ9WDAA5/ (DOI: 10.5281/zenodo.24659604) — src/lean/ParityEntropyCodeV3.lean#L128-L131

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem ParityEntropyCodeV3.bit_eq_one_iff_testBit (x j : Nat) :
    (x >>> j) % 2 = 1 ↔ x.testBit j = true := by sorry
