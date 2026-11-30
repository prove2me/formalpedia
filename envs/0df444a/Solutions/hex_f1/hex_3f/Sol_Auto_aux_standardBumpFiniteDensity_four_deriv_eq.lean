-- Prove2me | solution 1 for Auto.aux_standardBumpFiniteDensity_four_deriv_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:06:02.788192+00:00
-- url     : https://prove2.me/submissions/e626ad92-7fc5-4024-b38a-63645aa88be8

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
    deriv (aux_standardBumpFiniteDensity 4) x =
      (aux_standardBumpFiniteDensity 3 (x + aux_standardBumpRadius 3) -
        aux_standardBumpFiniteDensity 3 (x - aux_standardBumpRadius 3)) /
        (2 * aux_standardBumpRadius 3) :=
  (aux_standardBumpFiniteDensity_succ_hasDerivAt 2 x).deriv
end Auto
