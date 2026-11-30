-- Prove2me | Theorems.hex_3a.hex_76.Thm_Auto_aux_atomicOne_extendLeft_prod
-- name    : Auto.aux_atomicOne_extendLeft_prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:52:55.291739+00:00
-- url     : https://prove2.me/theorems/3a7648ce-d07f-4aad-a7d4-634d27173b64
-- title:
--   Auto: aux atomic One extend Left prod
-- statement:
--   The Auto construction uses the aux atomic One extend Left prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12142-L12152
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12142-L12152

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

theorem Auto.aux_atomicOne_extendLeft_prod :
    ∏ j, C_gaussianBumpDecay
      ((OrderedFinpartition.atomic 1).extendLeft.partSize j) 4 =
      C_gaussianBumpDecay 1 4 * C_gaussianBumpDecay 1 4 := by sorry
