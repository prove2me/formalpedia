-- Prove2me | Theorems.hex_0e.hex_dd.Thm_Auto_aux_N3_middle_middle_term_le
-- name    : Auto.aux_N3_middle_middle_term_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:03:55.343125+00:00
-- url     : https://prove2.me/theorems/0edd5d98-248e-494d-bd81-012a8a48ef5d
-- title:
--   Auto: aux N3 middle middle term le
-- statement:
--   The Auto construction uses the aux N3 middle middle term le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12709-L12737
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12709-L12737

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

theorem Auto.aux_N3_middle_middle_term_le :
    C_derivativeEstimateForG
        (((OrderedFinpartition.atomic 1).extendMiddle aux_faaAtomicOneIndex).extendMiddle
          aux_faaAtomicOneMiddleIndex).length *
        (∏ j, C_gaussianBumpDecay
          (((((OrderedFinpartition.atomic 1).extendMiddle aux_faaAtomicOneIndex).extendMiddle
            aux_faaAtomicOneMiddleIndex).partSize j)) 5) ≤
      51217920 := by sorry
