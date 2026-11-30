-- Prove2me | solution 1 for Auto.aux_standardBumpFiniteDensity_four_third_deriv_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:15:52.57941+00:00
-- url     : https://prove2.me/submissions/d80aefaa-ae85-499f-ac66-3c7618fea3a7

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_e5.hex_eb.Thm_Auto_aux_standardBumpFiniteDensity_four_third_hasDerivAt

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
    deriv (deriv (deriv (aux_standardBumpFiniteDensity 4))) x =
      (deriv (deriv (aux_standardBumpFiniteDensity 3)) (x + aux_standardBumpRadius 3) -
        deriv (deriv (aux_standardBumpFiniteDensity 3)) (x - aux_standardBumpRadius 3)) /
        (2 * aux_standardBumpRadius 3) :=
  (aux_standardBumpFiniteDensity_four_third_hasDerivAt x).deriv
end Auto
