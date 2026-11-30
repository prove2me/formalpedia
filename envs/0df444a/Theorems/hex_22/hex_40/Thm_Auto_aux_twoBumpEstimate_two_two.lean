-- Prove2me | Theorems.hex_22.hex_40.Thm_Auto_aux_twoBumpEstimate_two_two
-- name    : Auto.aux_twoBumpEstimate_two_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:50:04.359399+00:00
-- url     : https://prove2.me/theorems/2240baf5-2ae7-56ef-94db-bd585474e39d
-- title:
--   Auto: aux two Bump Estimate two two
-- statement:
--   Source label `Auto.twoBumpEstimate`; auxiliary for
--    `twoBumpEstimate`, recording the
--   only specialization of its final constant claim used later.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6670-L6671
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6670-L6671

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

theorem Auto.aux_twoBumpEstimate_two_two : C_twoBumpEstimate 2 2 = 16 := by sorry
