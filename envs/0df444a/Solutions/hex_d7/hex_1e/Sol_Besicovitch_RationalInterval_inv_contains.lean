-- Prove2me | solution 1 for Besicovitch.RationalInterval.inv_contains
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:14:07.30854+00:00
-- url     : https://prove2.me/submissions/62d7c9fa-f94f-41db-a386-dd5e1c05f6c1

module
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Definitions.hex_29.hex_43.Def_Besicovitch_Certificates_RationalInterval

set_option autoImplicit false
@[expose] public section
public section
open Set
open Besicovitch
open Besicovitch.RationalInterval
namespace Besicovitch.RationalInterval
theorem _root_.solution {I : RationalInterval} {x : ℝ} (hx : I.Contains x)
    (h : 0 < I.lower ∨ I.upper < 0) : (I.inv h).Contains x⁻¹ := by
  change (↑(1 / I.upper) : ℝ) ≤ x⁻¹ ∧ x⁻¹ ≤ ↑(1 / I.lower)
  norm_num only [Rat.cast_div, Rat.cast_one]
  norm_num [Contains] at hx
  rcases h with h | h
  · have hl : 0 < x := lt_of_lt_of_le (by exact_mod_cast h) hx.1
    constructor
    · simpa [one_div] using one_div_le_one_div_of_le hl hx.2
    · simpa [one_div] using one_div_le_one_div_of_le (by exact_mod_cast h) hx.1
  · have hu : x < 0 := lt_of_le_of_lt hx.2 (by exact_mod_cast h)
    constructor
    · simpa [one_div] using
        one_div_le_one_div_of_neg_of_le (by exact_mod_cast h) hx.2
    · simpa [one_div] using one_div_le_one_div_of_neg_of_le hu hx.1
end Besicovitch.RationalInterval
