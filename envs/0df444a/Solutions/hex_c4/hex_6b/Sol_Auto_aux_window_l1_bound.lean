-- Prove2me | solution 1 for Auto.aux_window_l1_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:10:35.62556+00:00
-- url     : https://prove2.me/submissions/2fbe871d-1ab3-4e4d-9228-b2fc843ddbff

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_95.hex_ce.Thm_Auto_aux_bracket_integral_two
public import Theorems.hex_3b.hex_1b.Thm_Auto_aux_bracket_integrable_two

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (phi : SchwartzMap ℝ ℝ)
    (hwin : cnWindow C_uniPair N_uniPair phi) :
    (∫ x : ℝ, ‖phi x‖) ≤ 16 * C_uniPair := by
  have hpoint : ∀ x : ℝ, ‖phi x‖ ≤ 8 * C_uniPair * bracketBump x ^ 2 := by
    intro x
    rw [Real.norm_eq_abs]
    exact aux_window_decay phi hwin x
  have hmajor : Integrable (fun x : ℝ => 8 * C_uniPair * bracketBump x ^ 2) := by
    exact aux_bracket_integrable_two.const_mul _
  calc
    (∫ x : ℝ, ‖phi x‖) ≤ ∫ x : ℝ, 8 * C_uniPair * bracketBump x ^ 2 := by
      exact integral_mono phi.integrable.norm hmajor (fun x => hpoint x)
    _ = 8 * C_uniPair * (∫ x : ℝ, bracketBump x ^ 2) := by
      rw [integral_const_mul]
    _ = 16 * C_uniPair := by rw [aux_bracket_integral_two]; ring
end Auto
