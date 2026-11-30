-- Prove2me | solution 1 for ThreeSum.WeightedGlobalNativeTupleWitness.tuple_witness
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T10:38:36.601327+00:00
-- url     : https://prove2.me/submissions/819d6ec7-045f-4740-8f1f-a273c6072bc8

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_f2.hex_38.Def_Submission_Weighted_Global_TernaryRepeatedWords
import Definitions.hex_2c.hex_57.Def_Submission_Weighted_Global_TernaryGoodOutputCatalog
import Definitions.hex_69.hex_03.Def_Submission_Weighted_Global_TernaryNativeTupleWitness
import Theorems.hex_17.hex_dd.Thm_ThreeSum_WeightedGlobalNativeTupleWitness_positional_ofFn
import Theorems.hex_12.hex_8f.Thm_Light_getElem_powList
import Theorems.hex_1a.hex_92.Thm_Light_length_powList
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_76.hex_e2.Thm_P2M_ThreeSum_TernaryCoverRegularity_mapEdge_symm__4d2d267acd4d
import Theorems.hex_21.hex_52.Thm_P2M_ThreeSum_TernaryCoverRegularity_reindex_symm__dc387cbb7851
import Theorems.hex_17.hex_6e.Thm_ThreeSum_HashFamily_hashMap_apply
import Theorems.hex_3b.hex_ee.Thm_ThreeSum_LayerCounts_mem_edgeSet
import Theorems.hex_56.hex_53.Thm_ThreeSum_LayerCounts_mem_vertices
import Theorems.hex_bf.hex_62.Thm_ThreeSum_LightPolynomialCoefficient_raw_zero
import Theorems.hex_27.hex_65.Thm_ThreeSum_RadixKeyLists_mem_tuples
import Theorems.hex_7b.hex_92.Thm_ThreeSum_SubsetAddress_isMask_zero
import Theorems.hex_3b.hex_95.Thm_ThreeSum_SubsetAddress_layerOffset_zero
import Theorems.hex_75.hex_0d.Thm_ThreeSum_SubsetAddress_natPositions_card
import Theorems.hex_28.hex_92.Thm_ThreeSum_SubsetAddress_weight_zero
import Theorems.hex_73.hex_bd.Thm_ThreeSum_TernaryAddresses_codes_length
import Theorems.hex_a5.hex_07.Thm_ThreeSum_TernaryBankEnumeration_wordList_length
import Theorems.hex_42.hex_be.Thm_ThreeSum_TernaryBankEnumeration_wordList_sum
import Theorems.hex_5c.hex_d8.Thm_ThreeSum_TernaryBank_mem_bank
import Theorems.hex_ed.hex_ce.Thm_ThreeSum_TernaryBank_mem_lowerWords
import Theorems.hex_22.hex_f2.Thm_ThreeSum_TernaryBank_mem_nearWords
import Theorems.hex_5e.hex_f7.Thm_ThreeSum_TernaryCoverRegularity_left_mapEdge
import Theorems.hex_cd.hex_34.Thm_ThreeSum_TernaryCoverRegularity_left_swapEdge
import Theorems.hex_90.hex_54.Thm_ThreeSum_TernaryCoverRegularity_mapEdge_symm
import Theorems.hex_e2.hex_12.Thm_ThreeSum_TernaryCoverRegularity_output_mapEdge
import Theorems.hex_e8.hex_07.Thm_ThreeSum_TernaryCoverRegularity_reindex_symm
import Theorems.hex_d6.hex_19.Thm_ThreeSum_TernaryCoverRegularity_right_mapEdge
import Theorems.hex_cd.hex_a1.Thm_ThreeSum_TernaryCoverRegularity_right_swapEdge
import Theorems.hex_d8.hex_c4.Thm_ThreeSum_TernaryCoverRegularity_swapEdge_swapEdge
import Theorems.hex_40.hex_b8.Thm_ThreeSum_TernaryEnumeration_mem_digits
import Theorems.hex_3f.hex_0d.Thm_ThreeSum_TernaryNearEnumeration_codes_length
import Theorems.hex_f0.hex_1f.Thm_ThreeSum_TernaryNearEnumeration_mem_digits
import Theorems.hex_a0.hex_d9.Thm_ThreeSum_TernarySignedDigits_carryNat_zero
import Theorems.hex_42.hex_e9.Thm_ThreeSum_TernarySignedReduction_mem_carryCatalog
import Theorems.hex_df.hex_35.Thm_ThreeSum_TernaryWantedCanonicalPairs_rowCells_append
import Theorems.hex_0b.hex_d3.Thm_ThreeSum_TernaryWantedCanonicalPairs_rowCells_length
import Theorems.hex_33.hex_5b.Thm_ThreeSum_TernaryWantedCanonicalPairs_wantedCodes_length
import Theorems.hex_13.hex_01.Thm_ThreeSum_TernaryWantedCanonical_wantedCodes_length
import Theorems.hex_1b.hex_ee.Thm_ThreeSum_TernaryWantedLittleEndian_wantedCodes_length
import Theorems.hex_d7.hex_36.Thm_ThreeSum_TernaryWantedRadix_mem_localBucket
import Theorems.hex_63.hex_8d.Thm_ThreeSum_WeightedAddresses_codes_length
import Theorems.hex_b6.hex_11.Thm_ThreeSum_WeightedBankEnumeration_mem_bank
import Theorems.hex_b6.hex_c9.Thm_ThreeSum_WeightedBankEnumeration_wordList_cost
import Theorems.hex_e0.hex_1f.Thm_ThreeSum_WeightedBankEnumeration_wordList_length
import Theorems.hex_29.hex_ee.Thm_ThreeSum_WeightedEnumeration_digitCost_one
import Theorems.hex_f4.hex_d2.Thm_ThreeSum_WeightedEnumeration_digitCost_two
import Theorems.hex_82.hex_5e.Thm_ThreeSum_WeightedEnumeration_digitCost_zero
import Theorems.hex_46.hex_e5.Thm_ThreeSum_WeightedEnumeration_mem_digits
import Theorems.hex_90.hex_6f.Thm_ThreeSum_WeightedGlobalBank_mem_bank
import Theorems.hex_3a.hex_15.Thm_ThreeSum_WeightedGlobalBank_mem_nearWords
import Theorems.hex_b4.hex_af.Thm_ThreeSum_WeightedGlobalGoodOutputCatalog_mapCodes_length
import Theorems.hex_7a.hex_ff.Thm_ThreeSum_WeightedGlobalGoodOutputCatalog_mem_records
import Theorems.hex_be.hex_dc.Thm_ThreeSum_WeightedGlobalGoodOutputCatalog_raws_length
import Theorems.hex_18.hex_12.Thm_ThreeSum_WeightedGlobalGoodOutputCatalog_wordCodes_length
import Theorems.hex_b9.hex_20.Thm_ThreeSum_WeightedGlobalNativeCoverWitness_vector_record_witness
import Theorems.hex_65.hex_b6.Thm_ThreeSum_WeightedNearBankEnumeration_mem_nearWords
import Theorems.hex_6c.hex_4b.Thm_ThreeSum_WeightedNearEnumeration_codes_length
import Theorems.hex_be.hex_66.Thm_ThreeSum_WeightedNearEnumeration_mem_digits
attribute [local simp] Light.getElem_powList
attribute [local simp] Light.length_powList
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
attribute [local simp] P2M_ThreeSum_TernaryCoverRegularity_mapEdge_symm__4d2d267acd4d
attribute [local simp] P2M_ThreeSum_TernaryCoverRegularity_reindex_symm__dc387cbb7851
attribute [local simp] ThreeSum.HashFamily.hashMap_apply
attribute [local simp] ThreeSum.LayerCounts.mem_edgeSet
attribute [local simp] ThreeSum.LayerCounts.mem_vertices
attribute [local simp] ThreeSum.LightPolynomialCoefficient.raw_zero
attribute [local simp] ThreeSum.SubsetAddress.isMask_zero
attribute [local simp] ThreeSum.SubsetAddress.layerOffset_zero
attribute [local simp] ThreeSum.SubsetAddress.natPositions_card
attribute [local simp] ThreeSum.SubsetAddress.weight_zero
attribute [local simp] ThreeSum.TernaryAddresses.codes_length
attribute [local simp] ThreeSum.TernaryBank.mem_bank
attribute [local simp] ThreeSum.TernaryBank.mem_lowerWords
attribute [local simp] ThreeSum.TernaryBank.mem_nearWords
attribute [local simp] ThreeSum.TernaryBankEnumeration.wordList_length
attribute [local simp] ThreeSum.TernaryBankEnumeration.wordList_sum
attribute [local simp] ThreeSum.TernaryCoverRegularity.left_mapEdge
attribute [local simp] ThreeSum.TernaryCoverRegularity.left_swapEdge
attribute [local simp] ThreeSum.TernaryCoverRegularity.mapEdge_symm
attribute [local simp] ThreeSum.TernaryCoverRegularity.output_mapEdge
attribute [local simp] ThreeSum.TernaryCoverRegularity.reindex_symm
attribute [local simp] ThreeSum.TernaryCoverRegularity.right_mapEdge
attribute [local simp] ThreeSum.TernaryCoverRegularity.right_swapEdge
attribute [local simp] ThreeSum.TernaryCoverRegularity.swapEdge_swapEdge
attribute [local simp] ThreeSum.TernaryEnumeration.mem_digits
attribute [local simp] ThreeSum.TernaryNearEnumeration.codes_length
attribute [local simp] ThreeSum.TernaryNearEnumeration.mem_digits
attribute [local simp] ThreeSum.TernarySignedDigits.carryNat_zero
attribute [local simp] ThreeSum.TernarySignedReduction.mem_carryCatalog
attribute [local simp] ThreeSum.TernaryWantedCanonical.wantedCodes_length
attribute [local simp] ThreeSum.TernaryWantedCanonicalPairs.rowCells_append
attribute [local simp] ThreeSum.TernaryWantedCanonicalPairs.rowCells_length
attribute [local simp] ThreeSum.TernaryWantedCanonicalPairs.wantedCodes_length
attribute [local simp] ThreeSum.TernaryWantedLittleEndian.wantedCodes_length
attribute [local simp] ThreeSum.TernaryWantedRadix.mem_localBucket
attribute [local simp] ThreeSum.WeightedAddresses.codes_length
attribute [local simp] ThreeSum.WeightedBankEnumeration.mem_bank
attribute [local simp] ThreeSum.WeightedBankEnumeration.wordList_cost
attribute [local simp] ThreeSum.WeightedBankEnumeration.wordList_length
attribute [local simp] ThreeSum.WeightedEnumeration.digitCost_one
attribute [local simp] ThreeSum.WeightedEnumeration.digitCost_two
attribute [local simp] ThreeSum.WeightedEnumeration.digitCost_zero
attribute [local simp] ThreeSum.WeightedEnumeration.mem_digits
attribute [local simp] ThreeSum.WeightedGlobalBank.mem_bank
attribute [local simp] ThreeSum.WeightedGlobalBank.mem_nearWords
attribute [local simp] ThreeSum.WeightedGlobalGoodOutputCatalog.mapCodes_length
attribute [local simp] ThreeSum.WeightedGlobalGoodOutputCatalog.mem_records
attribute [local simp] ThreeSum.WeightedGlobalGoodOutputCatalog.raws_length
attribute [local simp] ThreeSum.WeightedGlobalGoodOutputCatalog.wordCodes_length
attribute [local simp] ThreeSum.WeightedNearBankEnumeration.mem_nearWords
attribute [local simp] ThreeSum.WeightedNearEnumeration.codes_length
attribute [local simp] ThreeSum.WeightedNearEnumeration.mem_digits



set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalNativeTupleWitness
open Finset TernaryJointType WeightedGlobalLocalParameters TernaryCoverLocal WeightedGlobalCoverGoodMaps
open WeightedGlobalNativeCoverWitness TernaryExtensionEncoding TernaryFixedDictionaries
open scoped BigOperators
variable {p m : ℕ} [Fact p.Prime]
set_option maxHeartbeats 3000000
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace ThreeSum.WeightedGlobalNativeTupleWitness
theorem _root_.solution (maps : I → Weight m p) (B τ : ℕ)
    (hcover : ∀ a b : ZMod p, ∃ i, WeightedGlobalCoverFrequency.Covers m p B τ (maps i) (a,b))
    {r : ℕ} (a b : Fin r → ZMod p) :
    ∃ occurrence : Fin r → I, ∃ edge : Fin r → ActualEdge m,
      (List.ofFn fun i => leftRecord (occurrence i) (edge i))∈
        RadixKeyLists.tuples (TernaryCanonicalDictionaries.records false maps B) r ∧
      (List.ofFn fun i => rightRecord (occurrence i) (edge i))∈
        RadixKeyLists.tuples (TernaryCanonicalDictionaries.records true maps B) r ∧
      (List.ofFn fun i => (occurrence i, (⟨output (edge i),output_mem_vertices (edge i)⟩ :
        WeightedGlobalGoodOutputCatalog.Output m)))∈
        RadixKeyLists.tuples (WeightedGlobalGoodOutputCatalog.records maps τ) r ∧
      Radix.positionalHash (p : ℤ) (TernaryCanonicalDictionaries.native false maps)
        (List.ofFn fun i => leftRecord (occurrence i) (edge i))=(coefficientCode a : ℤ) ∧
      Radix.positionalHash (p : ℤ) (TernaryCanonicalDictionaries.native true maps)
        (List.ofFn fun i => rightRecord (occurrence i) (edge i))=(coefficientCode b : ℤ) ∧
      Radix.positionalHash (p : ℤ) (WeightedGlobalGoodOutputCatalog.key maps)
        (List.ofFn fun i => (occurrence i, (⟨output (edge i),output_mem_vertices (edge i)⟩ :
          WeightedGlobalGoodOutputCatalog.Output m)))=(coefficientCode (a+b) : ℤ) := by
  classical
  obtain ⟨occ,edge,h⟩ := vector_record_witness maps B τ hcover a b
  refine ⟨occ,edge,?_,?_,?_,?_,?_,?_⟩
  · apply (RadixKeyLists.mem_tuples _ _ _).mpr
    refine ⟨by simp,?_⟩
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact (h i).2.1
  · apply (RadixKeyLists.mem_tuples _ _ _).mpr
    refine ⟨by simp,?_⟩
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact (h i).2.2.1
  · apply (RadixKeyLists.mem_tuples _ _ _).mpr
    refine ⟨by simp,?_⟩
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact (WeightedGlobalGoodOutputCatalog.mem_records maps τ _).mpr (h i).1
  · apply positional_ofFn
    intro i
    simp only [TernaryCanonicalDictionaries.native,Bool.false_eq_true,↓reduceIte,(h i).2.2.2.1]
  · apply positional_ofFn
    intro i
    simp only [TernaryCanonicalDictionaries.native,↓reduceIte,(h i).2.2.2.2.1]
  · apply positional_ofFn
    intro i
    simp only [WeightedGlobalGoodOutputCatalog.key,WeightedGlobalGoodOutputCatalog.native,Prod.fst,Prod.snd]
    rw [(h i).2.2.2.2.2]
    rfl
end ThreeSum.WeightedGlobalNativeTupleWitness
