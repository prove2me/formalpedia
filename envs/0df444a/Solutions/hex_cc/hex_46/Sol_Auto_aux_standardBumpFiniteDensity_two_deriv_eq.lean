-- Prove2me | solution 1 for Auto.aux_standardBumpFiniteDensity_two_deriv_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:05:32.122731+00:00
-- url     : https://prove2.me/submissions/4cab5252-d3dd-440c-b585-4ade35b42ecb

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_8d.hex_fa.Thm_Auto_aux_standardBumpFiniteDensity_succ_hasDerivAt

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (x : ℝ) :
    deriv (aux_standardBumpFiniteDensity 2) x =
      (aux_standardBumpFiniteDensity 1 (x + aux_standardBumpRadius 1) -
        aux_standardBumpFiniteDensity 1 (x - aux_standardBumpRadius 1)) /
        (2 * aux_standardBumpRadius 1) :=
  (aux_standardBumpFiniteDensity_succ_hasDerivAt 0 x).deriv
end Auto
