-- Prove2me | solution 1 for QEC.Bounds.BPTSquareLattice.coordinateRangeSeparated_of_even_cornerCutoutComponents
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T08:44:30.743825+00:00
-- url     : https://prove2.me/submissions/454f5f54-5357-4072-9a9e-a83a1b27f396

import Definitions.hex_3f.hex_82.Def_QEC_Bounds_GeometricLocalityTradeoff_BlockRecursion
import Definitions.hex_2f.hex_7f.Def_QEC_Bounds_BPTSeparatedUnion
import Definitions.hex_c1.hex_38.Def_QEC_Bounds_GeometricLocalityTradeoff_SquarePartition
import Theorems.hex_9c.hex_41.Thm_QEC_Bounds_BPTSquareLattice_mem_rectangle_iff
import Theorems.hex_45.hex_5e.Thm_QEC_Bounds_BPTSquareLattice_CoordinateRangeSeparated_mono
import Theorems.hex_d8.hex_b1.Thm_QEC_Bounds_BPTSquareLattice_CoordinateRangeSeparated_symm
import Theorems.hex_4d.hex_19.Thm_QEC_Bounds_BPTSquareLattice_coordinateRangeSeparated_tile_of_row_gap
import Theorems.hex_77.hex_77.Thm_QEC_Bounds_BPTSquareLattice_coordinateRangeSeparated_tile_of_column_gap
import Theorems.hex_1f.hex_76.Thm_QEC_Bounds_BPTSquareLattice_coordinateRangeSeparated_of_cornerCutout_diagonal_succ_succ
import Theorems.hex_d7.hex_4d.Thm_QEC_Bounds_BPTSquareLattice_coordinateRangeSeparated_of_cornerCutout_diagonal_succ_pred
import Theorems.hex_9d.hex_12.Thm_QEC_Bounds_BPTSquareLattice_sameColor_tileIndex_relation
import Theorems.hex_07.hex_68.Thm_QEC_Bounds_BPTCommutingProjectorModel_isotypicSectorBlockTransportLeft_toLinearEquiv_apply_tmul_of_apply_eq
import Theorems.hex_b2.hex_91.Thm_QEC_Bounds_BPTCommutingProjectorModel_jointBCSectorEmbeddingLeft_apply_tmul
import Theorems.hex_13.hex_8e.Thm_QEC_Bounds_BPTCommutingProjectorModel_jointBCSectorEmbeddingRight_apply_tmul
import Theorems.hex_36.hex_63.Thm_QEC_Bounds_BPTCommutingProjectorModel_mem_regionSubsystem_selected_iff
import Theorems.hex_3b.hex_33.Thm_QEC_Bounds_BPTCommutingProjectorModel_productBlockRegrouping_apply_tmul
import Theorems.hex_0f.hex_89.Thm_QEC_Bounds_BPTCommutingProjectorModel_productBlockRegrouping_apply_tmul_tmul
import Theorems.hex_e0.hex_d2.Thm_QEC_Bounds_BPTCommutingProjectorModel_regionSubsystem_selected
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_15.hex_1b.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_apply
import Theorems.hex_66.hex_69.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_toOperator
import Theorems.hex_34.hex_06.Thm_QEC_Semantics_DensityOperator_tensorDensity_toOperator
import Theorems.hex_74.hex_6e.Thm_QEC_Semantics_FiniteMatrixEntropy_log2Matrix_apply
import Theorems.hex_90.hex_7a.Thm_QEC_Semantics_FiniteMatrixEntropy_logMatrix_apply
import Theorems.hex_e1.hex_98.Thm_QEC_Semantics_FiniteSubsystem_card_complementCoordinates
import Theorems.hex_9a.hex_13.Thm_QEC_Semantics_FiniteSubsystem_card_selectedCoordinates
import Theorems.hex_0f.hex_78.Thm_QEC_Semantics_FiniteSubsystem_extendLocal_apply_localEmbedding
import Theorems.hex_09.hex_f3.Thm_QEC_Semantics_FiniteSubsystem_localEmbedding_apply
import Theorems.hex_66.hex_50.Thm_QEC_Semantics_FiniteSubsystem_selectedPartialTrace_toLinearMap
import Theorems.hex_7c.hex_8d.Thm_QEC_Semantics_OperatorMatrix_matrixUnit_apply
import Theorems.hex_9b.hex_1a.Thm_QEC_Semantics_QuantumChannel_comp_apply
import Theorems.hex_e5.hex_80.Thm_QEC_Semantics_QuantumChannel_id_apply
import Theorems.hex_55.hex_bb.Thm_QEC_Semantics_Qubit_localXSupport_apply
import Theorems.hex_b3.hex_00.Thm_QEC_Semantics_Qubit_localZSupport_apply
import Theorems.hex_a9.hex_33.Thm_QEC_Semantics_QuditSubsystem_additionalRetainedFactorSwap_apply_tmul
import Theorems.hex_0d.hex_8d.Thm_QEC_Semantics_QuditSubsystem_registerFactorizationWithReference_apply_tmul
import Theorems.hex_58.hex_f5.Thm_QEC_Semantics_QuditSubsystem_replacementFactorizedKraus_operator
import Theorems.hex_52.hex_8c.Thm_QEC_Semantics_QuditSubsystem_selectedReferenceReordering_apply_tmul
import Theorems.hex_6c.hex_00.Thm_QEC_Semantics_QuditSubsystem_selectedReferenceTransport_apply_tmul
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] QEC.Bounds.BPTCommutingProjectorModel.isotypicSectorBlockTransportLeft_toLinearEquiv_apply_tmul_of_apply_eq
attribute [local simp] QEC.Bounds.BPTCommutingProjectorModel.jointBCSectorEmbeddingLeft_apply_tmul
attribute [local simp] QEC.Bounds.BPTCommutingProjectorModel.jointBCSectorEmbeddingRight_apply_tmul
attribute [local simp] QEC.Bounds.BPTCommutingProjectorModel.mem_regionSubsystem_selected_iff
attribute [local simp] QEC.Bounds.BPTCommutingProjectorModel.productBlockRegrouping_apply_tmul
attribute [local simp] QEC.Bounds.BPTCommutingProjectorModel.productBlockRegrouping_apply_tmul_tmul
attribute [local simp] QEC.Bounds.BPTCommutingProjectorModel.regionSubsystem_selected
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_apply
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_toOperator
attribute [local simp] QEC.Semantics.DensityOperator.tensorDensity_toOperator
attribute [local simp] QEC.Semantics.FiniteMatrixEntropy.log2Matrix_apply
attribute [local simp] QEC.Semantics.FiniteMatrixEntropy.logMatrix_apply
attribute [local simp] QEC.Semantics.FiniteSubsystem.card_complementCoordinates
attribute [local simp] QEC.Semantics.FiniteSubsystem.card_selectedCoordinates
attribute [local simp] QEC.Semantics.FiniteSubsystem.extendLocal_apply_localEmbedding
attribute [local simp] QEC.Semantics.FiniteSubsystem.localEmbedding_apply
attribute [local simp] QEC.Semantics.FiniteSubsystem.selectedPartialTrace_toLinearMap
attribute [local simp] QEC.Semantics.OperatorMatrix.matrixUnit_apply
attribute [local simp] QEC.Semantics.QuantumChannel.comp_apply
attribute [local simp] QEC.Semantics.QuantumChannel.id_apply
attribute [local simp] QEC.Semantics.Qubit.localXSupport_apply
attribute [local simp] QEC.Semantics.Qubit.localZSupport_apply
attribute [local simp] QEC.Semantics.QuditSubsystem.additionalRetainedFactorSwap_apply_tmul
attribute [local simp] QEC.Semantics.QuditSubsystem.registerFactorizationWithReference_apply_tmul
attribute [local simp] QEC.Semantics.QuditSubsystem.replacementFactorizedKraus_operator
attribute [local simp] QEC.Semantics.QuditSubsystem.selectedReferenceReordering_apply_tmul
attribute [local simp] QEC.Semantics.QuditSubsystem.selectedReferenceTransport_apply_tmul
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator


attribute [local simp] QEC.Bounds.BPTSquareLattice.mem_rectangle_iff

set_option autoImplicit false
noncomputable section
open QEC
open QEC.Bounds
open Classical
open Semantics
universe u v
open QEC.Bounds.BPTSquareLattice
namespace QEC.Bounds.BPTSquareLattice
theorem _root_.solution
    (L : BPTSquareLattice) {blockWidth margin range : Nat}
    (hblockWidth : 0 < blockWidth) (hrangeBlock : range ≤ blockWidth)
    (hrangeMargin : range ≤ margin) (component : Nat × Nat → Finset L.Site)
    (hcomponentTile : ∀ index, component index ⊆ L.tile blockWidth index)
    (hcomponentNotCorner : ∀ index site, site ∈ component index →
      ¬ L.cornerCutout blockWidth margin site)
    (parityOffset : Nat) (leftIndex rightIndex : Nat × Nat)
    (hevenLeft : Even (leftIndex.1 + leftIndex.2 + parityOffset))
    (hevenRight : Even (rightIndex.1 + rightIndex.2 + parityOffset))
    (hne : leftIndex ≠ rightIndex) :
    L.CoordinateRangeSeparated range (component leftIndex) (component rightIndex) := by
  rcases sameColor_tileIndex_relation parityOffset leftIndex rightIndex hevenLeft hevenRight hne with
      hrowForward | hrowBackward | hcolumnForward | hcolumnBackward |
        hdiagonalUp | hdiagonalDown | hdiagonalLeftUp | hdiagonalLeftDown
  · exact CoordinateRangeSeparated.mono L
      (L.coordinateRangeSeparated_tile_of_row_gap hrangeBlock leftIndex rightIndex hrowForward)
      (hcomponentTile leftIndex) (hcomponentTile rightIndex)
  · exact CoordinateRangeSeparated.symm L (CoordinateRangeSeparated.mono L
      (L.coordinateRangeSeparated_tile_of_row_gap hrangeBlock rightIndex leftIndex hrowBackward)
      (hcomponentTile rightIndex) (hcomponentTile leftIndex))
  · exact CoordinateRangeSeparated.mono L
      (L.coordinateRangeSeparated_tile_of_column_gap hrangeBlock leftIndex rightIndex
        hcolumnForward)
      (hcomponentTile leftIndex) (hcomponentTile rightIndex)
  · exact CoordinateRangeSeparated.symm L (CoordinateRangeSeparated.mono L
      (L.coordinateRangeSeparated_tile_of_column_gap hrangeBlock rightIndex leftIndex
        hcolumnBackward)
      (hcomponentTile rightIndex) (hcomponentTile leftIndex))
  · have hrightIndex : (leftIndex.1 + 1, leftIndex.2 + 1) = rightIndex := by
      apply Prod.ext <;> omega
    exact L.coordinateRangeSeparated_of_cornerCutout_diagonal_succ_succ
      hblockWidth hrangeMargin leftIndex (component leftIndex) (component rightIndex)
      (hcomponentTile leftIndex)
      (fun site hsite => hcomponentNotCorner leftIndex site hsite)
      (by simpa only [hrightIndex] using hcomponentTile rightIndex)
  · have hleftIndex : (leftIndex.1, rightIndex.2 + 1) = leftIndex := by
      apply Prod.ext <;> omega
    have hrightIndex : (leftIndex.1 + 1, rightIndex.2) = rightIndex := by
      apply Prod.ext <;> omega
    exact L.coordinateRangeSeparated_of_cornerCutout_diagonal_succ_pred
      hblockWidth hrangeMargin (leftIndex.1, rightIndex.2)
      (component leftIndex) (component rightIndex)
      (by simpa only [hleftIndex] using hcomponentTile leftIndex)
      (fun site hsite => hcomponentNotCorner leftIndex site hsite)
      (by simpa only [hrightIndex] using hcomponentTile rightIndex)
  · have hrightIndex : (rightIndex.1, leftIndex.2 + 1) = rightIndex := by
      apply Prod.ext <;> omega
    have hleftIndex : (rightIndex.1 + 1, leftIndex.2) = leftIndex := by
      apply Prod.ext <;> omega
    exact CoordinateRangeSeparated.symm L
      (L.coordinateRangeSeparated_of_cornerCutout_diagonal_succ_pred
        hblockWidth hrangeMargin (rightIndex.1, leftIndex.2)
        (component rightIndex) (component leftIndex)
        (by simpa only [hrightIndex] using hcomponentTile rightIndex)
        (fun site hsite => hcomponentNotCorner rightIndex site hsite)
        (by simpa only [hleftIndex] using hcomponentTile leftIndex))
  · have hleftIndex : (rightIndex.1 + 1, rightIndex.2 + 1) = leftIndex := by
      apply Prod.ext <;> omega
    exact CoordinateRangeSeparated.symm L
      (L.coordinateRangeSeparated_of_cornerCutout_diagonal_succ_succ
        hblockWidth hrangeMargin rightIndex (component rightIndex) (component leftIndex)
        (hcomponentTile rightIndex)
        (fun site hsite => hcomponentNotCorner rightIndex site hsite)
        (by simpa only [hleftIndex] using hcomponentTile leftIndex))
end QEC.Bounds.BPTSquareLattice
