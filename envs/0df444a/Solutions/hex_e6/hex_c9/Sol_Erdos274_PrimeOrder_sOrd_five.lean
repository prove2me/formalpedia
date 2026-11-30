-- Prove2me | solution 1 for Erdos274.PrimeOrder.sOrd_five
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:15:30.774151+00:00
-- url     : https://prove2.me/submissions/5c08a126-5483-4bec-813b-2336c01e4ac1

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Theorems.hex_52.hex_e7.Thm_Erdos274_PrimeOrder_sOrd_def
public import Theorems.hex_c0.hex_f1.Thm_Erdos274_PrimeOrder_primesBelow_five
public import Theorems.hex_db.hex_4a.Thm_Erdos274_PrimeOrder_ordMod_five_two
public import Theorems.hex_b4.hex_f8.Thm_Erdos274_PrimeOrder_ordMod_five_three
public import Theorems.hex_d4.hex_d5.Thm_Erdos274_divisorClosure_empty
public import Theorems.hex_62.hex_ef.Thm_Erdos274_divisorClosure_singleton
public import Theorems.hex_a6.hex_9a.Thm_Erdos274_divisorMass_empty
public import Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
public import Theorems.hex_d8.hex_d0.Thm_Erdos274_mass_empty
attribute [local simp] Erdos274.divisorClosure_empty
attribute [local simp] Erdos274.divisorClosure_singleton
attribute [local simp] Erdos274.divisorMass_empty
attribute [local simp] Erdos274.divisorMass_singleton
attribute [local simp] Erdos274.mass_empty



set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.PrimeOrder
open Finset
namespace Erdos274.PrimeOrder
theorem _root_.solution : sOrd 5 = 97 / 1296 := by
  simp only [sOrd_def, primesBelow_five]
  norm_num [ordMod_five_two, ordMod_five_three]
end Erdos274.PrimeOrder
