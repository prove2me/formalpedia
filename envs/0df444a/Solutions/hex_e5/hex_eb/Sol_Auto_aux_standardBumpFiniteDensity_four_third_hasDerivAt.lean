-- Prove2me | solution 1 for Auto.aux_standardBumpFiniteDensity_four_third_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:13:05.2712+00:00
-- url     : https://prove2.me/submissions/453b3e2b-16fe-46ae-9c47-cda862904b8d

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_89.hex_a4.Thm_Auto_aux_standardBump_differenceQuotient_hasDerivAt
public import Theorems.hex_7a.hex_0f.Thm_Auto_aux_standardBumpFiniteDensity_three_second_hasDerivAt
public import Theorems.hex_30.hex_d9.Thm_Auto_aux_standardBumpFiniteDensity_three_second_deriv_eq
public import Theorems.hex_5d.hex_73.Thm_Auto_aux_standardBumpFiniteDensity_four_second_deriv_eq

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
    HasDerivAt (deriv (deriv (aux_standardBumpFiniteDensity 4)))
      ((deriv (deriv (aux_standardBumpFiniteDensity 3)) (x + aux_standardBumpRadius 3) -
        deriv (deriv (aux_standardBumpFiniteDensity 3)) (x - aux_standardBumpRadius 3)) /
        (2 * aux_standardBumpRadius 3)) x := by
  have heq : deriv (deriv (aux_standardBumpFiniteDensity 4)) = fun y : ℝ =>
      (deriv (aux_standardBumpFiniteDensity 3) (y + aux_standardBumpRadius 3) -
        deriv (aux_standardBumpFiniteDensity 3) (y - aux_standardBumpRadius 3)) /
        (2 * aux_standardBumpRadius 3) := by
    funext y
    exact aux_standardBumpFiniteDensity_four_second_deriv_eq y
  rw [heq]
  exact aux_standardBump_differenceQuotient_hasDerivAt
    (deriv (aux_standardBumpFiniteDensity 3))
    (deriv (deriv (aux_standardBumpFiniteDensity 3)))
    (aux_standardBumpRadius 3) x (fun z => by
      rw [aux_standardBumpFiniteDensity_three_second_deriv_eq]
      exact aux_standardBumpFiniteDensity_three_second_hasDerivAt z)
end Auto
