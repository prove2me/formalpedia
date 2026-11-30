-- Prove2me | solution 1 for Auto.aux_mainBumpOneLongTwo_sum_range_two_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:04:19.506253+00:00
-- url     : https://prove2.me/submissions/eaf33dd4-0674-4774-b11c-c02939d7742a

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {M : Type*} [AddCommMonoid M]
    (q : ℕ → M) (K : ℕ) :
    (∑ j ∈ Finset.range (2 * K), q j) =
      (∑ j ∈ Finset.range K, q (2 * j)) +
        ∑ j ∈ Finset.range K, q (2 * j + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
      simp only [Nat.mul_succ, Finset.sum_range_succ, ih]
      ac_rfl
end Auto
