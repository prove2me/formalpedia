-- Prove2me | solution 1 for Nikodym.Params.half_le_floor
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-28T17:40:36.86869+00:00
-- url     : https://prove2.me/submissions/4dc2c31b-87d6-4251-96ab-66a8d026fbee

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem solution {y : ℝ} (hy : 2 ≤ y) : y / 2 ≤ ⌊y⌋₊ := by
  have h := Nat.lt_floor_add_one y
  linarith
