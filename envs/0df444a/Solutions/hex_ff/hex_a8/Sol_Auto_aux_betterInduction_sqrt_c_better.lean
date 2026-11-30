-- Prove2me | solution 1 for Auto.aux_betterInduction.sqrt_c_better
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:43:03.726609+00:00
-- url     : https://prove2.me/submissions/42085354-878c-40f7-97df-ec5acfad5b59

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_67.hex_b5.Thm_Auto_aux_betterInduction_A_nonneg
public import Theorems.hex_61.hex_e1.Thm_Auto_aux_betterInduction_c_better_eq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
open Auto.aux_betterInduction
namespace Auto.aux_betterInduction
theorem _root_.solution (k : ℕ) :
    Real.sqrt (C_betterInduction k) = A * (k + 2 : ℕ) + Real.sqrt 2 := by
  rw [c_better_eq, Real.sqrt_sq_eq_abs, abs_of_nonneg]
  exact add_nonneg (mul_nonneg A_nonneg (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
end Auto.aux_betterInduction
