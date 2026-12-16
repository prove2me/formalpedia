-- Prove2me | Theorems.hex_3e.hex_73.Thm_Prove2MeBabaiPathSpectrum_spectrum_eq_interval
-- name    : Prove2MeBabaiPathSpectrum.spectrum_eq_interval
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T05:30:59.503395+00:00
-- url     : https://prove2.me/theorems/3e73ddea-585c-51de-a78e-1ce5a53534e0
-- title:
--   Exact path spectrum for every admissible size
-- statement:
--   For all n≥2 and 1≤k<n, the k-spectrum of the path on n vertices is the interval of integers from the ceiling of n/(n−k) through k+1. [Original source](https://arxiv.org/abs/2409.04869) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/babai-spectrum-paths/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/BabaiPathSpectrum.lean)
-- source:
--   Johnson, Kaya and Matzke, Babai numbers and Babai spectra of paths and cycles, Conjecture 2.1, https://arxiv.org/abs/2409.04869

import Definitions.hex_c8.hex_50.Def_Prove2MeBabaiPathSpectrum

open Prove2MeBabaiPathSpectrum

open scoped BigOperators

theorem Prove2MeBabaiPathSpectrum.spectrum_eq_interval (n k : ℕ) (_hn : 2 ≤ n) (_hk : 1 ≤ k) (_hkn : k < n) :
    spectrum n k = Set.Icc ⌈(n : ℚ) / (n-k : ℕ)⌉₊ (k+1) := by sorry
