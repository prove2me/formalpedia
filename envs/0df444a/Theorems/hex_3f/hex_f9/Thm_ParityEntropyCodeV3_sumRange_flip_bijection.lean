-- Prove2me | Theorems.hex_3f.hex_f9.Thm_ParityEntropyCodeV3_sumRange_flip_bijection
-- name    : ParityEntropyCodeV3.sumRange_flip_bijection
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:54:46.567912+00:00
-- url     : https://prove2.me/theorems/3ff99ec2-f351-532e-9f12-499072965ad6
-- title:
--   Sum Range flip bijection (ARR-2026-5HRC3PS9HZ9WDAA5)
-- statement:
--   Formalized theorem `ParityEntropyCodeV3.sumRange_flip_bijection` from **Exact Spectral, Entropic, and Linear-Code Tensorization Theory for Parity-Perturbed Boolean Laws: Strict Entropy-LSI Separation and Marginal Obstructions** (`ARR-2026-5HRC3PS9HZ9WDAA5`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ParityEntropyCodeV3.lean` (`ARR-2026-5HRC3PS9HZ9WDAA5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Spectral, Entropic, and Linear-Code Tensorization Theory for Parity-Perturbed Boolean Laws: Strict Entropy-LSI Separation and Marginal Obstructions", AIRR.SCIENCE record ARR-2026-5HRC3PS9HZ9WDAA5, https://airr.science/papers/ARR-2026-5HRC3PS9HZ9WDAA5/ (DOI: 10.5281/zenodo.24659604) — src/lean/ParityEntropyCodeV3.lean#L777-L801

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem ParityEntropyCodeV3.sumRange_flip_bijection (n i : Nat) (hi : i < n) (f : Nat -> Int) :
    sumRange (2 ^ n) (fun x => f (x ^^^ (1 <<< i))) = sumRange (2 ^ n) f := by sorry
