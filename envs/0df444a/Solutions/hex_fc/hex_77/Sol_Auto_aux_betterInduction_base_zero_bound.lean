-- Prove2me | solution 1 for Auto.aux_betterInduction.base_zero_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:42:21.874995+00:00
-- url     : https://prove2.me/submissions/1e624f66-28a1-4823-a5d3-a9e2e5319791

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_27.hex_d2.Thm_Auto_aux_betterInduction_one_le_A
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
theorem _root_.solution (n : ℕ) :
    (2 : ℝ) + n ≤ C_betterInduction n := by
  rw [c_better_eq]
  let y : ℝ := A * (n + 2 : ℕ) + Real.sqrt 2
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn2 : 0 ≤ ((n + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hbase : ((n + 2 : ℕ) : ℝ) ≤ A * ((n + 2 : ℕ) : ℝ) := by
    simpa using mul_le_mul_of_nonneg_right one_le_A hn2
  have hy : (2 : ℝ) + n ≤ y := by
    dsimp [y]
    norm_num at hbase ⊢
    linarith
  have hyone : 1 ≤ y := by linarith
  have hyprod : 0 ≤ y * (y - 1) :=
    mul_nonneg (by linarith) (by linarith)
  change (2 : ℝ) + n ≤ y ^ (2 : ℕ)
  nlinarith
end Auto.aux_betterInduction
