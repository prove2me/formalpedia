-- Prove2me | solution 2 for Auto.aux_odd_sum_le_double_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:12:14.445284+00:00
-- url     : https://prove2.me/submissions/a7c8204c-602f-49e9-81d7-1560d457d44d

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (p : ℕ → ℝ)
    (hpos : ∀ j, 0 ≤ p j) (J : ℕ) :
    (∑ j ∈ Finset.range J, p (2 * j + 1)) ≤
      ∑ r ∈ Finset.range (2 * J), p r := by
  induction J with
  | zero => simp
  | succ J ih =>
      rw [Finset.sum_range_succ]
      have htwo : 2 * (J + 1) = (2 * J + 1) + 1 := by omega
      rw [htwo, Finset.sum_range_succ, Finset.sum_range_succ]
      linarith [hpos (2 * J)]
end Auto
