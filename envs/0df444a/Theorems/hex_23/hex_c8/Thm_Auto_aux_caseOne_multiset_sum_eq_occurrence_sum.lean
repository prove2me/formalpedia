-- Prove2me | Theorems.hex_23.hex_c8.Thm_Auto_aux_caseOne_multiset_sum_eq_occurrence_sum
-- name    : Auto.aux_caseOne_multiset_sum_eq_occurrence_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:27:49.636034+00:00
-- url     : https://prove2.me/theorems/23c8c4e5-727a-5670-8258-38f30cc03f70
-- title:
--   Auto: aux case One multiset sum eq occurrence sum
-- statement:
--   The Auto construction uses the aux case One multiset sum eq occurrence sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7428-L7440
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7428-L7440

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section

theorem Auto.aux_caseOne_multiset_sum_eq_occurrence_sum
    {R : Type*} [AddCommMonoid R] (P : Multiset (SequencePair × Fin 2))
    (F : SequencePair × Fin 2 → R) :
    (P.map F).sum = ∑ k : Fin P.card, F (caseOneOccurrence P k) := by sorry
