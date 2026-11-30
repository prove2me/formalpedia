-- Prove2me | solution 1 for Auto.aux_integrable_standardBump
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:58:34.369125+00:00
-- url     : https://prove2.me/submissions/8d652967-67a7-4cac-a09c-e89f401fb079

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_5f.hex_19.Thm_Auto_aux_standardBump_aestronglyMeasurable
public import Theorems.hex_a7.hex_e7.Thm_Auto_aux_standardBump_abs_le_majorant

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution : Integrable standardBump := by
  apply (integrable_inv_one_add_sq.const_mul 12).mono'
    aux_standardBump_aestronglyMeasurable
  filter_upwards [] with x
  simpa only [Real.norm_eq_abs] using aux_standardBump_abs_le_majorant x
end Auto
