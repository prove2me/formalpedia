-- Prove2me | Theorems.hex_43.hex_ae.Thm_Nikodym_LowerBound_exists_weighted_index
-- name    : Nikodym.LowerBound.exists_weighted_index
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:47:22.297635+00:00
-- url     : https://prove2.me/theorems/43ae7073-33f6-5885-9ab6-fac173824911
-- title:
--   Lower Bound: exists weighted index
-- statement:
--   Blueprint C07: a component whose degree is no larger, relatively, than its line count.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Arithmetic/WeightedSelection.lean#L21-L39
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Arithmetic/WeightedSelection.lean#L21-L39

import Mathlib
import Definitions.hex_f3.hex_2f.Def_Nikodym_LowerBound_Arithmetic_WeightedSelection
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset

theorem Nikodym.LowerBound.exists_weighted_index {ι : Type*} (s : Finset ι) (L Δ : ι → ℕ) (D : ℕ)
    (hL : 0 < ∑ i ∈ s, L i) (hΔ : ∀ i ∈ s, 0 < Δ i) (hD : ∑ i ∈ s, Δ i ≤ D) :
    ∃ i ∈ s, 0 < L i ∧ (∑ j ∈ s, L j) * Δ i ≤ L i * D := by sorry
