-- Prove2me | solution 1 for QEC.Coding.ProductExpansion.card_badSecondImagePairs_mul_penalty_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T11:28:27.588642+00:00
-- url     : https://prove2.me/submissions/ee11fa52-e9c2-4c35-9b53-6030e3eb79fb

import Definitions.hex_74.hex_98.Def_QEC_Coding_ExpanderCodes_ProductExpansionProbability
import Definitions.hex_b5.hex_7c.Def_QEC_Coding_ExpanderCodes_ProductExpansionPairProbability
import Theorems.hex_4d.hex_89.Thm_QEC_Coding_ProductExpansion_card_badSecondImagePairs_le
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_a0.hex_17.Thm_QEC_Coding_ProductExpansion_HammingWeight_neg
import Theorems.hex_c7.hex_f4.Thm_QEC_Coding_ProductExpansion_card_badGeneratorsForDistance_mul_field_pow_length_le_choose_sum
import Theorems.hex_55.hex_8e.Thm_QEC_Coding_ProductExpansion_column_transpose
import Theorems.hex_c4.hex_9e.Thm_QEC_Coding_ProductExpansion_row_transpose
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Coding.ProductExpansion.HammingWeight_neg
attribute [local simp] QEC.Coding.ProductExpansion.column_transpose
attribute [local simp] QEC.Coding.ProductExpansion.row_transpose
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator



set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.ProductExpansion
universe u v
variable {F : Type u} {W R R' : Type v}
variable [Field F] [Fintype F] [DecidableEq F]
variable [Fintype W] [DecidableEq W]
variable [hRFinite : Fintype R] [hR'Finite : Fintype R']
namespace QEC.Coding.ProductExpansion
theorem _root_.solution (d : Nat) :
    Nat.card (badSecondImagePairs
        (F := F) (W := W) (R := R) (R' := R') d) *
        (Nat.card F) ^ Fintype.card W ≤
      ((Nat.card F) ^ Fintype.card R' *
        (∑ t : Fin d,
          Nat.choose (Fintype.card W) t.1 * (Nat.card F) ^ t.1)) *
        Nat.card (LocalMatrixPair
          (F := F) (W := W) (R := R) (R' := R')) := by
  calc
    Nat.card (badSecondImagePairs
        (F := F) (W := W) (R := R) (R' := R') d) *
        (Nat.card F) ^ Fintype.card W ≤
      (Nat.card (Matrix R W F) * Nat.card (badGeneratorsForDistance
          (F := F) (W := W) (R := R') d)) *
        (Nat.card F) ^ Fintype.card W :=
      Nat.mul_le_mul_right _ (card_badSecondImagePairs_le
        (F := F) (W := W) (R := R) (R' := R') d)
    _ = Nat.card (Matrix R W F) *
        (Nat.card (badGeneratorsForDistance
          (F := F) (W := W) (R := R') d) *
          (Nat.card F) ^ Fintype.card W) := by ac_rfl
    _ ≤ Nat.card (Matrix R W F) *
        (((Nat.card F) ^ Fintype.card R' *
          (∑ t : Fin d,
            Nat.choose (Fintype.card W) t.1 * (Nat.card F) ^ t.1)) *
          Nat.card (Matrix R' W F)) :=
      Nat.mul_le_mul_left _
        (card_badGeneratorsForDistance_mul_field_pow_length_le_choose_sum
          (F := F) (W := W) (R := R') d)
    _ = _ := by
      simp only [LocalMatrixPair, Nat.card_prod]
      ac_rfl
end QEC.Coding.ProductExpansion
