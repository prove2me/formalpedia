-- Prove2me | Theorems.hex_09.hex_a3.Thm_Auto_aux_C_gaussianEstimate_bound
-- name    : Auto.aux_C_gaussianEstimate_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:51:36.112564+00:00
-- url     : https://prove2.me/theorems/09a34153-0bf6-441a-a611-85a72df454ef
-- title:
--   Auto: aux C gaussian Estimate bound
-- statement:
--   The Auto construction uses the aux C gaussian Estimate bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11007-L11036
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11007-L11036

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

theorem Auto.aux_C_gaussianEstimate_bound (n : ℕ) :
    C_gaussianEstimate n ≤ (2 : ℝ) ^ (7 * (n + 1) ^ 2) := by sorry
