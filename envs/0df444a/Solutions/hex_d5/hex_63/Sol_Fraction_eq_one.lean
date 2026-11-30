-- Prove2me | solution 1 for Fraction.eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:09:08.386832+00:00
-- url     : https://prove2.me/submissions/89307f95-e083-44db-9e08-8bb4f66c61eb

import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Theorems.hex_16.hex_4d.Thm_Fraction_Fraction_coe
import Theorems.hex_29.hex_e6.Thm_Fraction_ofPos_coe
attribute [local simp] Fraction.Fraction_coe
attribute [local simp] Fraction.ofPos_coe

set_option autoImplicit true
open scoped unitInterval
noncomputable section
open Fraction
namespace Fraction
theorem _root_.solution {n : ℕ} (n_pos : 0 < n) : Fraction n_pos (le_refl n) = 1 := by
  ext
  rw [Fraction_coe, div_self]
  simp
  exact Nat.cast_ne_zero.mpr (ne_of_gt n_pos)
end Fraction
