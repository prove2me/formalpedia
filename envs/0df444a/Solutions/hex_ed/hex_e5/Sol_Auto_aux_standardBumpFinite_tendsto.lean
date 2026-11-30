-- Prove2me | solution 1 for Auto.aux_standardBumpFinite_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:26:34.491431+00:00
-- url     : https://prove2.me/submissions/94ec9e9e-51e8-41bc-b118-9385b0e99a66

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_9b.hex_07.Thm_Auto_aux_standardBumpFinite_tendsto_sincProduct
public import Theorems.hex_96.hex_45.Thm_Auto_aux_standardBump_eq_sincTprod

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
    Tendsto (fun n : ℕ => standardBumpFinite n x) atTop (nhds (standardBump x)) := by
  rw [aux_standardBump_eq_sincTprod]
  exact aux_standardBumpFinite_tendsto_sincProduct x
end Auto
