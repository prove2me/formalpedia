-- Prove2me | solution 1 for Auto.aux_phiThree.factorA_deriv_one_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:12:36.498941+00:00
-- url     : https://prove2.me/submissions/a304d064-8617-4d32-9ee0-b60b2f0ed3d0

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_dd.hex_06.Thm_Auto_aux_phiThree_norm_iteratedDeriv_factorA_le
public import Theorems.hex_84.hex_bb.Thm_Auto_aux_phiThree_factorA_scale_one

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
open Auto.aux_phiThree
namespace Auto.aux_phiThree
theorem _root_.solution (k : ℤ) (x : ℝ) :
    ‖iteratedDeriv 1 (factorA k) x‖ ≤ 4 := by
  calc
    ‖iteratedDeriv 1 (factorA k) x‖ ≤
        (2 : ℝ) ^ k * ((2 : ℝ) ^ (-k)) ^ (1 : ℕ) *
          ((2 * Real.pi) ^ (1 : ℕ) / ((1 : ℕ) + 1 : ℝ)) := by
      simpa only using norm_iteratedDeriv_factorA_le k 1 (by norm_num) x
    _ = Real.pi := by rw [factorA_scale_one]; ring
    _ ≤ 4 := Real.pi_le_four
end Auto.aux_phiThree
