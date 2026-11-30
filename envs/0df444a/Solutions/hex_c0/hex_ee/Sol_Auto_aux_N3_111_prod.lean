-- Prove2me | solution 1 for Auto.aux_N3_111_prod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:53:26.657155+00:00
-- url     : https://prove2.me/submissions/0b1aad54-71c3-4ba1-bb60-b7420bd69f85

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
theorem _root_.solution :
    (∏ j, C_gaussianBumpDecay
      ((OrderedFinpartition.atomic 1).extendLeft.extendLeft.partSize j) 5) =
      C_gaussianBumpDecay 1 5 * C_gaussianBumpDecay 1 5 * C_gaussianBumpDecay 1 5 := by
  change (∏ _ : Fin 3, C_gaussianBumpDecay 1 5) =
    C_gaussianBumpDecay 1 5 * C_gaussianBumpDecay 1 5 * C_gaussianBumpDecay 1 5
  simp
  ring
end Auto
