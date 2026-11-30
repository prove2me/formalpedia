-- Prove2me | solution 1 for Auto.aux_standardBumpFiniteDensity_two_deriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:08:29.271195+00:00
-- url     : https://prove2.me/submissions/294298f8-935b-47cd-a91e-2229a5bf92d2

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_6f.hex_9c.Thm_Auto_aux_standardBumpRadius_pos
public import Theorems.hex_0a.hex_0a.Thm_Auto_aux_intervalDifferenceQuotient_le_of_lipschitz
public import Theorems.hex_f0.hex_6a.Thm_Auto_aux_standardBumpFiniteDensity_one_lipschitz
public import Theorems.hex_cc.hex_46.Thm_Auto_aux_standardBumpFiniteDensity_two_deriv_eq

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
    |deriv (aux_standardBumpFiniteDensity 2) x| ≤ 8 := by
  rw [aux_standardBumpFiniteDensity_two_deriv_eq]
  exact aux_intervalDifferenceQuotient_le_of_lipschitz
    (aux_standardBumpFiniteDensity 1) 8 (aux_standardBumpRadius 1) x
    (aux_standardBumpRadius_pos _) aux_standardBumpFiniteDensity_one_lipschitz
end Auto
