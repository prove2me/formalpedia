-- Prove2me | solution 2 for Nikodym.Params.half_le_floor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:20:48.269401+00:00
-- url     : https://prove2.me/submissions/300826c8-fd0a-4949-9eda-e595380c8b12

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters

set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}
namespace Nikodym.Params
theorem _root_.solution {y : ℝ} (hy : 2 ≤ y) : y / 2 ≤ ⌊y⌋₊ := by
  have hy0 : 0 ≤ y := zero_le_two.trans hy
  have : (⌊y⌋₊ : ℝ) > y - 1 := by
    have := Nat.lt_floor_add_one y
    linarith
  have : y - 1 ≥ y / 2 := by linarith
  linarith
end Nikodym.Params
