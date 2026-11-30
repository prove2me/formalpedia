-- Prove2me | solution 1 for Auto.aux_reductionBracketPrev_spaced
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:45:30.334963+00:00
-- url     : https://prove2.me/submissions/2dc5dcd2-2a5a-4667-8f4e-a7b59787be0e

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_d3.hex_a0.Thm_Auto_shift_mem_A


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (D : ReductionData) :
    SpacedSequence (aux_reductionBracketPrev D) := by
  unfold aux_reductionBracketPrev
  convert shift_mem_A D.a_spaced (-1) using 1; ring_nf
end Auto
