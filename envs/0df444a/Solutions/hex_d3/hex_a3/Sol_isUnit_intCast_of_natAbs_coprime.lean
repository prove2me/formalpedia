-- Prove2me | solution 1 for isUnit_intCast_of_natAbs_coprime
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T08:46:03.716181+00:00
-- url     : https://prove2.me/submissions/033ecbed-9a9e-4e52-8486-b382ce9209ea

import Definitions.hex_6b.hex_30.Def_Polychromatic_Colouring
import Definitions.hex_25.hex_32.Def_Polychromatic_PolychromNumber
import Definitions.hex_a4.hex_81.Def_Polychromatic_ForMathlib_Misc
import Mathlib.Algebra.Ring.AddAut
import Definitions.hex_0e.hex_30.Def_Polychromatic_FourThree_Combi_BlockColour
import Theorems.hex_f3.hex_41.Thm_HasPolychromColouring_neg__f341ff
import Theorems.hex_e9.hex_70.Thm_IsPolychrom_neg
import Theorems.hex_0d.hex_b6.Thm_hasPolychromColouring_neg
import Theorems.hex_1d.hex_66.Thm_hasPolychromColouring_univ
import Theorems.hex_1e.hex_b0.Thm_polychromNumber_pair
import Theorems.hex_91.hex_5e.Thm_polychromNumber_singleton
import Theorems.hex_ac.hex_59.Thm_polychromNumber_univ
attribute [local simp] hasPolychromColouring_neg
attribute [local simp] hasPolychromColouring_univ
attribute [local simp] polychromNumber_pair
attribute [local simp] polychromNumber_singleton
attribute [local simp] polychromNumber_univ



set_option autoImplicit true
open Finset Pointwise
theorem _root_.solution {n : ℕ} {b : ℤ}
    (h : Nat.gcd b.natAbs n = 1) :
    IsUnit (Int.cast b : ZMod n) := by
  have hu : IsUnit (b.natAbs : ZMod n) := (ZMod.isUnit_iff_coprime _ _).mpr h
  rcases Int.natAbs_eq b with hb | hb <;> rw [hb] <;>
    simp only [Int.cast_natCast, Int.cast_neg] <;> first | exact hu | exact hu.neg
