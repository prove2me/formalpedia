-- Prove2me | solution 1 for Auto.aux_faaAtomicOne_extendLeft_sum_middle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:08:20.341362+00:00
-- url     : https://prove2.me/submissions/7514a0e5-fd0e-434c-a7f2-b9c203b7e959

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (F : OrderedFinpartition 3 → ℝ) :
    (∑ x : Fin (OrderedFinpartition.atomic 1).extendLeft.length,
      F ((OrderedFinpartition.atomic 1).extendLeft.extendMiddle x)) =
      F ((OrderedFinpartition.atomic 1).extendLeft.extendMiddle (0 : Fin 2)) +
        F ((OrderedFinpartition.atomic 1).extendLeft.extendMiddle (1 : Fin 2)) := by
  change (∑ x : Fin 2,
    F ((OrderedFinpartition.atomic 1).extendLeft.extendMiddle x)) = _
  rw [Fin.sum_univ_two]
end Auto
