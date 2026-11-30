-- Prove2me | Theorems.hex_02.hex_59.Thm_Auto_aux_inv_two_pi_lt_sixth
-- name    : Auto.aux_inv_two_pi_lt_sixth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:27:50.347723+00:00
-- url     : https://prove2.me/theorems/02596c45-5c28-5774-a5f9-7f5690f5685b
-- title:
--   Auto: aux inv two pi lt sixth
-- statement:
--   The Auto construction uses the aux inv two pi lt sixth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10912-L10917
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10912-L10917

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

theorem Auto.aux_inv_two_pi_lt_sixth : (2 * Real.pi)⁻¹ < (1 / 6 : ℝ) := by sorry
