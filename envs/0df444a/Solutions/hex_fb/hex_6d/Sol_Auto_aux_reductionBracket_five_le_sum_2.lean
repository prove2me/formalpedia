-- Prove2me | solution 2 for Auto.aux_reductionBracket_five_le_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:46:41.530255+00:00
-- url     : https://prove2.me/submissions/725d0bcd-ce1a-46a5-b1d0-7db67db227a6

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (f : Fin 8 → ℝ)
    (h5 : 0 ≤ f 5) (h6 : 0 ≤ f 6) (h7 : 0 ≤ f 7) :
    f 0 + f 1 + f 2 + f 3 + f 4 ≤ ∑ slot : Fin 8, f slot := by
  simp [Fin.sum_univ_succ]
  nlinarith
end Auto
