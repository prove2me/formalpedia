-- Prove2me | Theorems.hex_13.hex_b8.Thm_Auto_aux_standardBumpBaseDensity_integrable
-- name    : Auto.aux_standardBumpBaseDensity_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:42:12.203443+00:00
-- url     : https://prove2.me/theorems/13b8990f-26be-55ee-bbfc-67f3dcd5e292
-- title:
--   Auto: aux standard Bump Base Density integrable
-- statement:
--   For `Auto.standardBumpProperties`, the base density is
--   integrable.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L796-L800
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L796-L800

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

theorem Auto.aux_standardBumpBaseDensity_integrable :
    Integrable aux_standardBumpBaseDensity := by sorry
