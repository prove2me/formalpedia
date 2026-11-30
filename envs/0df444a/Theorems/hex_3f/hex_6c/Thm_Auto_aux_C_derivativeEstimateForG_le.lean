-- Prove2me | Theorems.hex_3f.hex_6c.Thm_Auto_aux_C_derivativeEstimateForG_le
-- name    : Auto.aux_C_derivativeEstimateForG_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:56:40.91145+00:00
-- url     : https://prove2.me/theorems/3f6c4a95-1f56-556a-99e8-d1b003411e88
-- title:
--   Auto: aux C derivative Estimate For G le
-- statement:
--   The Auto construction uses the aux C derivative Estimate For G le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11858-L11873
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11858-L11873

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

theorem Auto.aux_C_derivativeEstimateForG_le (q : ℕ) :
    C_derivativeEstimateForG q ≤ (q.factorial : ℝ) * (3 : ℝ) ^ (q + 1) := by sorry
