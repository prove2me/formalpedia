-- Prove2me | Theorems.hex_16.hex_73.Thm_Auto_aux_sum_orderedFinpartition_three
-- name    : Auto.aux_sum_orderedFinpartition_three
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:53:49.819124+00:00
-- url     : https://prove2.me/theorems/16732aa5-639a-48da-a8ea-85e85fba5f1e
-- title:
--   Auto: aux sum ordered Finpartition three
-- statement:
--   The Auto construction uses the aux sum ordered Finpartition three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12555-L12597
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12555-L12597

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

theorem Auto.aux_sum_orderedFinpartition_three (F : OrderedFinpartition 3 → ℝ) :
    (∑ c : OrderedFinpartition 3, F c) =
      F (OrderedFinpartition.atomic 1).extendLeft.extendLeft +
        F ((OrderedFinpartition.atomic 1).extendLeft.extendMiddle (0 : Fin 2)) +
          F ((OrderedFinpartition.atomic 1).extendLeft.extendMiddle (1 : Fin 2)) +
            F (((OrderedFinpartition.atomic 1).extendMiddle aux_faaAtomicOneIndex).extendLeft) +
              F (((OrderedFinpartition.atomic 1).extendMiddle aux_faaAtomicOneIndex).extendMiddle
                aux_faaAtomicOneMiddleIndex) := by sorry
