-- Prove2me | Theorems.hex_0c.hex_ba.Thm_Auto_aux_C_gaussianBumpDecay_one_four_le
-- name    : Auto.aux_C_gaussianBumpDecay_one_four_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:52:46.813606+00:00
-- url     : https://prove2.me/theorems/0cbaaf70-0e38-52b1-b63d-3a1f9844970e
-- title:
--   Auto: aux C gaussian Bump Decay one four le
-- statement:
--   The Auto construction uses the aux C gaussian Bump Decay one four le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12171-L12183
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12171-L12183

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

theorem Auto.aux_C_gaussianBumpDecay_one_four_le :
    C_gaussianBumpDecay 1 4 ≤ 3600 := by sorry
