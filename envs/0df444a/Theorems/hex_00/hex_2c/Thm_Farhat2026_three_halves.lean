-- Prove2me | Theorems.hex_00.hex_2c.Thm_Farhat2026_three_halves
-- name    : Farhat2026.three_halves
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T01:05:47.998059+00:00
-- url     : https://prove2.me/theorems/002cf6eb-7abd-569b-aab9-d9f6882fd0dd
-- title:
--   Section 2: three items of size one half have fractional bin-packing optimum 3/2 but need two bins
-- statement:
--   For three items of size 1/2 the feasible configurations are the nonempty sets of at most two items. Every fractional cover has total weight at least 3/2, weight 1/2 on each pair attains 3/2, the set of all three items is not a configuration, and two configurations cover all items.
-- source:
--   S. Farhat, Maximin shares can require arbitrarily many extra copies, arXiv:2612.21395 (2026), Section 2, the bin-packing gap

import Definitions.hex_24.hex_b8.Def_Farhat2026_Defs
import Mathlib

namespace Farhat2026

open Finset

theorem three_halves :
    let conf := (univ : Finset (Finset (Fin 3))).filter
      (fun C => C.Nonempty ∧ ∑ _i ∈ C, (1 / 2 : ℝ) ≤ 1)
    (∀ x : Finset (Fin 3) → ℝ, (∀ C, 0 ≤ x C) →
        (∀ i, 1 ≤ ∑ C ∈ conf.filter (fun C => i ∈ C), x C) → 3 / 2 ≤ ∑ C ∈ conf, x C) ∧
    (∃ x : Finset (Fin 3) → ℝ, (∀ C, 0 ≤ x C) ∧
        (∀ i, 1 ≤ ∑ C ∈ conf.filter (fun C => i ∈ C), x C) ∧ ∑ C ∈ conf, x C = 3 / 2) ∧
    (univ : Finset (Fin 3)) ∉ conf ∧
    ∃ C₁ ∈ conf, ∃ C₂ ∈ conf, C₁ ∪ C₂ = univ := by
  sorry

end Farhat2026
