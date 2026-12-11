-- Prove2me | Theorems.hex_15.hex_b4.Thm_ParityEntropyCodeV3_xor_top_bit_low
-- name    : ParityEntropyCodeV3.xor_top_bit_low
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:54:22.286714+00:00
-- url     : https://prove2.me/theorems/15b4f665-0564-5c97-a913-abec814758cc
-- title:
--   Xor top bit low (ARR-2026-5HRC3PS9HZ9WDAA5)
-- statement:
--   Formalized theorem `ParityEntropyCodeV3.xor_top_bit_low` from **Exact Spectral, Entropic, and Linear-Code Tensorization Theory for Parity-Perturbed Boolean Laws: Strict Entropy-LSI Separation and Marginal Obstructions** (`ARR-2026-5HRC3PS9HZ9WDAA5`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ParityEntropyCodeV3.lean` (`ARR-2026-5HRC3PS9HZ9WDAA5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Spectral, Entropic, and Linear-Code Tensorization Theory for Parity-Perturbed Boolean Laws: Strict Entropy-LSI Separation and Marginal Obstructions", AIRR.SCIENCE record ARR-2026-5HRC3PS9HZ9WDAA5, https://airr.science/papers/ARR-2026-5HRC3PS9HZ9WDAA5/ (DOI: 10.5281/zenodo.24659604) — src/lean/ParityEntropyCodeV3.lean#L769-L771

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem ParityEntropyCodeV3.xor_top_bit_low (k x : Nat) (hx : x < 2 ^ k) :
    x ^^^ (1 <<< k) = x + 2 ^ k := by sorry
