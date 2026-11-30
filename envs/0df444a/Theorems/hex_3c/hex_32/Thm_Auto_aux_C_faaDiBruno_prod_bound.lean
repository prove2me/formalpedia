-- Prove2me | Theorems.hex_3c.hex_32.Thm_Auto_aux_C_faaDiBruno_prod_bound
-- name    : Auto.aux_C_faaDiBruno_prod_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:52:27.541302+00:00
-- url     : https://prove2.me/theorems/3c32269d-bbf6-5a2f-8e35-cfa560413d7c
-- title:
--   Auto: aux C faa Di Bruno prod bound
-- statement:
--   The Auto construction uses the aux C faa Di Bruno prod bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11984-L12004
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11984-L12004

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

theorem Auto.aux_C_faaDiBruno_prod_bound (N : ℕ) (c : OrderedFinpartition N) :
    ∏ j, C_gaussianBumpDecay (c.partSize j) (N + 2) ≤
      (2 : ℝ) ^ (N * (2 * N ^ 2 + 14 * N + 10)) := by sorry
