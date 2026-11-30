-- Prove2me | solution 1 for Auto.aux_faaDiBruno_partSize_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:40:28.208467+00:00
-- url     : https://prove2.me/submissions/10a52994-fa62-4e67-ae69-f1748d6b880c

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
theorem _root_.solution {N : ℕ} (c : OrderedFinpartition N) :
    ∑ j, c.partSize j = N := by
  simpa using Fintype.card_congr c.equivSigma
end Auto
