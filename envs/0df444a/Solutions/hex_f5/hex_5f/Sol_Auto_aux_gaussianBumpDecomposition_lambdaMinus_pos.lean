-- Prove2me | solution 1 for Auto.aux_gaussianBumpDecomposition_lambdaMinus_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:18:13.464154+00:00
-- url     : https://prove2.me/submissions/4d288a9e-8ac8-4cd1-8b74-90112d399e84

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
theorem _root_.solution {muMinus lambdaMinus : ℝ}
    (hmuMinus : 0 < muMinus) (hscale : 2 * muMinus ≤ 2 * lambdaMinus) :
    0 < lambdaMinus := by
  linarith
end Auto
