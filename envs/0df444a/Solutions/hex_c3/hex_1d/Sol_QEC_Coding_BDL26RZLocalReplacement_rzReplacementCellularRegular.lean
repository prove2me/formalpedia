-- Prove2me | solution 1 for QEC.Coding.BDL26RZLocalReplacement.rzReplacementCellularRegular
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T14:44:54.499339+00:00
-- url     : https://prove2.me/submissions/74f77659-f33d-435b-8fc8-71a7a62ff83e

import Definitions.hex_a5.hex_55.Def_QEC_Coding_FiniteAlternatingConstruction_LocalRegularity
import Definitions.hex_ff.hex_4c.Def_QEC_Coding_FiniteAlternatingConstruction_RZLocalReplacement
import Theorems.hex_e5.hex_66.Thm_QEC_Coding_BDL26FiniteAlternatingCore_alternatingCarrier_zero
import Theorems.hex_11.hex_36.Thm_QEC_Coding_BDL26FiniteAlternatingCore_finiteRx_source_val
import Theorems.hex_11.hex_36.Thm_QEC_Coding_BDL26FiniteAlternatingCore_finiteRx_target_val
import Theorems.hex_46.hex_0c.Thm_QEC_Coding_BDL26FiniteAlternatingCore_finiteRz_source_val
import Theorems.hex_ce.hex_63.Thm_QEC_Coding_BDL26FiniteAlternatingCore_finiteRz_target_val
import Theorems.hex_98.hex_91.Thm_QEC_Coding_BDL26FiniteTannerSquare_doubleCylinderEndInclusion_apply
import Theorems.hex_c1.hex_ff.Thm_QEC_Coding_BDL26FiniteTannerSquare_doubleCylinderRectangleCorner_injective
import Theorems.hex_7a.hex_39.Thm_QEC_Coding_BDL26FiniteTannerSquare_subdivisionGridVertex_fixedFace_injective
import Theorems.hex_04.hex_bd.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ0DoubleCylinderEdge_card
import Theorems.hex_53.hex_62.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ0DoubleCylinderVertex_card
import Theorems.hex_64.hex_79.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ0StarEdge_card
import Theorems.hex_42.hex_69.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ0StarVertex_card
import Theorems.hex_3c.hex_79.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ0SubdivisionEdge_card
import Theorems.hex_82.hex_ec.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ0SubdivisionVertex_card
import Theorems.hex_81.hex_58.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ4DoubleCylinderEdge_card
import Theorems.hex_24.hex_3c.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ4DoubleCylinderVertex_card
import Theorems.hex_e7.hex_d3.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ4StarEdge_card
import Theorems.hex_e5.hex_44.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ4StarVertex_card
import Theorems.hex_78.hex_3a.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ4SubdivisionEdge_card
import Theorems.hex_43.hex_cb.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ4SubdivisionVertex_card
import Theorems.hex_c9.hex_c0.Thm_QEC_Coding_BDL26TannerLocalRegularity_qDoubleCylinderEndRestriction_apply
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_1b.hex_82.Thm_QEC_Coding_FiniteSymplectic_form_apply
import Theorems.hex_cc.hex_7c.Thm_QEC_Coding_MultiscaleDecoder_historicalZeroSyndromeInput_supportFitsRadiusTwo
import Theorems.hex_1c.hex_8f.Thm_QEC_Coding_PauliSymplectic_binaryPauliKrausFamily_operator
import Theorems.hex_c0.hex_85.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_interactionLength_sym2_mk
import Theorems.hex_45.hex_cc.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_mem_interactionsAtLengthAtLeast_iff
import Theorems.hex_63.hex_5a.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_sym2_diag_not_mem_fixedGeneratorInteractions
import Theorems.hex_9e.hex_ab.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_sym2_mk_mem_fixedGeneratorInteractions_iff_actual_support
import Theorems.hex_1f.hex_70.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_sym2_mk_mem_interactionsAtLengthAtLeast_iff
import Theorems.hex_4a.hex_89.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_generatorOperator_adjoint_eq_self
import Theorems.hex_1e.hex_6a.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_generatorSupport_eq_support
import Theorems.hex_fd.hex_82.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_term_adjoint_eq_self
import Theorems.hex_8e.hex_16.Thm_QEC_Coding_dualChainComplex_boundary1
import Theorems.hex_f5.hex_f0.Thm_QEC_Coding_dualChainComplex_boundary2
import Theorems.hex_c4.hex_f5.Thm_QEC_Locality_MarkedSeparatorSpine_exposedSide_stop
import Theorems.hex_4d.hex_a2.Thm_QEC_Locality_NoEdgeBetween_symm
import Theorems.hex_35.hex_29.Thm_QEC_Locality_UnitSeparatedEmbedding2D_mem_gridCellQubits_iff
import Theorems.hex_96.hex_14.Thm_QEC_Locality_UnitSeparatedEmbedding2D_mem_gridOccupiedCells_iff
import Theorems.hex_27.hex_68.Thm_QEC_Locality_UnitSeparatedEmbedding2D_mem_qubitsInRectangle_iff
import Theorems.hex_78.hex_fd.Thm_QEC_Locality_centeredRectangleClippedGrowthRadius_zero
import Theorems.hex_43.hex_40.Thm_QEC_Locality_mem_centeredRectangleQubits_iff
import Theorems.hex_b8.hex_cf.Thm_QEC_Locality_mem_longInteractionEndpointQubits_iff
import Theorems.hex_7a.hex_45.Thm_QEC_Locality_mem_longNeighborsOf_iff
import Theorems.hex_3d.hex_e8.Thm_QEC_Locality_mem_squareQubits_iff
import Theorems.hex_c9.hex_3a.Thm_QEC_Locality_squareGrowthRadius_succ_sub
import Theorems.hex_11.hex_7e.Thm_QEC_Locality_squareGrowthRadius_zero
import Theorems.hex_81.hex_5a.Thm_QEC_QLDPC_CheckIncidence_mem_checkSupport
import Theorems.hex_70.hex_b2.Thm_QEC_QLDPC_CheckIncidence_mem_variableSupport
import Theorems.hex_6f.hex_d0.Thm_QEC_QLDPC_chainComplexBoundaryIncidence_checkSupport_inl
import Theorems.hex_56.hex_1b.Thm_QEC_QLDPC_chainComplexBoundaryIncidence_checkSupport_inr
import Theorems.hex_60.hex_55.Thm_QEC_QLDPC_chainComplexBoundaryIncidence_incident_inl
import Theorems.hex_d6.hex_a3.Thm_QEC_QLDPC_chainComplexBoundaryIncidence_incident_inr
import Theorems.hex_de.hex_26.Thm_QEC_QLDPC_chainComplexCSSRowCheck_support_eq_checkSupport
import Theorems.hex_5f.hex_32.Thm_QEC_QLDPC_chainComplexCSSRowCheck_support_inl
import Theorems.hex_e8.hex_fb.Thm_QEC_QLDPC_chainComplexCSSRowCheck_support_inr
import Theorems.hex_65.hex_ff.Thm_QEC_QLDPC_chainComplexCSSRowCheck_weight_inl
import Theorems.hex_60.hex_4a.Thm_QEC_QLDPC_chainComplexCSSRowCheck_weight_inr
import Theorems.hex_3e.hex_35.Thm_QEC_QLDPC_mem_chainComplexCSSRowChecks
import Theorems.hex_15.hex_1b.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_apply
import Theorems.hex_66.hex_69.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_toOperator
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
import Theorems.hex_58.hex_f5.Thm_QEC_Semantics_QuditSubsystem_replacementFactorizedKraus_operator
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] QEC.Coding.BDL26FiniteAlternatingCore.alternatingCarrier_zero
attribute [local simp] QEC.Coding.BDL26FiniteAlternatingCore.finiteRx_source_val
attribute [local simp] QEC.Coding.BDL26FiniteAlternatingCore.finiteRx_target_val
attribute [local simp] QEC.Coding.BDL26FiniteAlternatingCore.finiteRz_source_val
attribute [local simp] QEC.Coding.BDL26FiniteAlternatingCore.finiteRz_target_val
attribute [local simp] QEC.Coding.BDL26FiniteTannerSquare.doubleCylinderEndInclusion_apply
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ0DoubleCylinderEdge_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ0DoubleCylinderVertex_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ0StarEdge_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ0StarVertex_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ0SubdivisionEdge_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ0SubdivisionVertex_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ4DoubleCylinderEdge_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ4DoubleCylinderVertex_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ4StarEdge_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ4StarVertex_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ4SubdivisionEdge_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ4SubdivisionVertex_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.qDoubleCylinderEndRestriction_apply
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Coding.FiniteSymplectic.form_apply
attribute [local simp] QEC.Coding.MultiscaleDecoder.historicalZeroSyndromeInput_supportFitsRadiusTwo
attribute [local simp] QEC.Coding.PauliSymplectic.binaryPauliKrausFamily_operator
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.interactionLength_sym2_mk
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.mem_interactionsAtLengthAtLeast_iff
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.sym2_diag_not_mem_fixedGeneratorInteractions
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.sym2_mk_mem_fixedGeneratorInteractions_iff_actual_support
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.sym2_mk_mem_interactionsAtLengthAtLeast_iff
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.generatorOperator_adjoint_eq_self
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.generatorSupport_eq_support
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.term_adjoint_eq_self
attribute [local simp] QEC.Coding.dualChainComplex_boundary1
attribute [local simp] QEC.Coding.dualChainComplex_boundary2
attribute [local simp] QEC.Locality.MarkedSeparatorSpine.exposedSide_stop
attribute [local simp] QEC.Locality.UnitSeparatedEmbedding2D.mem_gridCellQubits_iff
attribute [local simp] QEC.Locality.UnitSeparatedEmbedding2D.mem_gridOccupiedCells_iff
attribute [local simp] QEC.Locality.UnitSeparatedEmbedding2D.mem_qubitsInRectangle_iff
attribute [local simp] QEC.Locality.centeredRectangleClippedGrowthRadius_zero
attribute [local simp] QEC.Locality.mem_centeredRectangleQubits_iff
attribute [local simp] QEC.Locality.mem_longInteractionEndpointQubits_iff
attribute [local simp] QEC.Locality.mem_longNeighborsOf_iff
attribute [local simp] QEC.Locality.mem_squareQubits_iff
attribute [local simp] QEC.Locality.squareGrowthRadius_succ_sub
attribute [local simp] QEC.Locality.squareGrowthRadius_zero
attribute [local simp] QEC.QLDPC.CheckIncidence.mem_checkSupport
attribute [local simp] QEC.QLDPC.CheckIncidence.mem_variableSupport
attribute [local simp] QEC.QLDPC.chainComplexBoundaryIncidence_checkSupport_inl
attribute [local simp] QEC.QLDPC.chainComplexBoundaryIncidence_checkSupport_inr
attribute [local simp] QEC.QLDPC.chainComplexBoundaryIncidence_incident_inl
attribute [local simp] QEC.QLDPC.chainComplexBoundaryIncidence_incident_inr
attribute [local simp] QEC.QLDPC.chainComplexCSSRowCheck_support_eq_checkSupport
attribute [local simp] QEC.QLDPC.chainComplexCSSRowCheck_support_inl
attribute [local simp] QEC.QLDPC.chainComplexCSSRowCheck_support_inr
attribute [local simp] QEC.QLDPC.chainComplexCSSRowCheck_weight_inl
attribute [local simp] QEC.QLDPC.chainComplexCSSRowCheck_weight_inr
attribute [local simp] QEC.QLDPC.mem_chainComplexCSSRowChecks
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_apply
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_toOperator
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
attribute [local simp] QEC.Semantics.QuditSubsystem.replacementFactorizedKraus_operator
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator


section
namespace QEC
namespace Coding
namespace BDL26RZLocalReplacement
open BDL26FiniteTannerSquare
open BDL26TannerLocalRegularity
private theorem localCornerVertex_injective
    (P : TannerSquarePresentation) (z : P.Z) (S : OddScale)
    (face : ZDoubleCylinderFace P z S) :
    Function.Injective (localCornerVertex P z S face) := by
  classical
  rcases face with copyFace | rectangle
  · rcases copyFace with ⟨copy, face⟩
    rintro ⟨firstI, firstJ⟩ ⟨secondI, secondJ⟩ h
    change
      (copy, subdivisionGridVertex (transposePresentation P) z S face.1
          (gridEndpoint face.2.1 firstI) (gridEndpoint face.2.2 firstJ)) =
        (copy, subdivisionGridVertex (transposePresentation P) z S face.1
          (gridEndpoint face.2.1 secondI) (gridEndpoint face.2.2 secondJ)) at h
    have hcoordinates := subdivisionGridVertex_fixedFace_injective
      (transposePresentation P) z S face.1
      (a₁ := (gridEndpoint face.2.1 firstI, gridEndpoint face.2.2 firstJ))
      (a₂ := (gridEndpoint face.2.1 secondI, gridEndpoint face.2.2 secondJ))
      (congrArg Prod.snd h)
    apply Prod.ext
    · fin_cases firstI <;> fin_cases secondI
      all_goals try rfl
      all_goals
        exfalso
        have hvalue := congrArg Fin.val (congrArg Prod.fst hcoordinates)
        simp [gridEndpoint, twoSelect, lowerGridIndex, upperGridIndex] at hvalue
    · fin_cases firstJ <;> fin_cases secondJ
      all_goals try rfl
      all_goals
        exfalso
        have hvalue := congrArg Fin.val (congrArg Prod.snd hcoordinates)
        simp [gridEndpoint, twoSelect, lowerGridIndex, upperGridIndex] at hvalue
  · exact doubleCylinderRectangleCorner_injective
      (transposePresentation P) z S rectangle
private theorem glueCornerVertex_injective
    (P : TannerSquarePresentation) (A : TannerSquareAdmissible P)
    (S : OddScale) (a : QZEdge P)
    (edge : QDoubleCylinderEdge (transposePresentation P) a.1.1 S) :
    Function.Injective (glueCornerVertex P A S a edge) := by
  intro firstEndpoint secondEndpoint hvertex
  have hselected := qToZDoubleCylinderVertex_injective
    P A a.1.1 a.1.2 a.2 S hvertex
  fin_cases firstEndpoint <;> fin_cases secondEndpoint <;> try rfl
  · exfalso
    exact qDoubleCylinderEdgeStart_ne_end
      (transposePresentation P) a.1.1 S edge (by
        simpa [glueCornerVertex, edgeEndpoint, twoSelect] using hselected)
  · exfalso
    exact qDoubleCylinderEdgeStart_ne_end
      (transposePresentation P) a.1.1 S edge (by
        simpa [glueCornerVertex, edgeEndpoint, twoSelect] using hselected.symm)
attribute [instance] baseScaleFiveRzXFintype baseScaleFiveRzQFintype
  baseScaleFiveRzZFintype baseScaleFiveRzFaceFintype
end BDL26RZLocalReplacement
end Coding
end QEC
end

set_option autoImplicit false
open QEC
open QEC.Coding
open QEC.Coding.BDL26RZLocalReplacement
open BDL26FiniteTannerSquare
open BDL26TannerLocalRegularity
namespace QEC.Coding.BDL26RZLocalReplacement
theorem _root_.solution
    (P : TannerSquarePresentation) (A3 : TannerSquareAdmissibleV3 P)
    (R : TannerSquareCellularRegular P) (S : OddScale) :
    TannerSquareCellularRegular
      (rzReplacementPresentation P
        A3.toTannerSquareAdmissibleV2.toTannerSquareAdmissible S) where
  faceXZ_injective := by
    classical
    let A : TannerSquareAdmissible P :=
      A3.toTannerSquareAdmissibleV2.toTannerSquareAdmissible
    intro firstFace secondFace hpairs
    have hfaceX := congrArg Prod.fst hpairs
    have hfaceZ := congrArg Prod.snd hpairs
    change rzFaceX P S firstFace = rzFaceX P S secondFace at hfaceX
    change rzFaceZ P A S firstFace = rzFaceZ P A S secondFace at hfaceZ
    rcases firstFace with ⟨firstLocalZ, firstLocalFace, firstBits⟩ |
        (⟨firstGlue, firstGlueEdge, firstEndpoint⟩ |
          ⟨firstOldFace, firstCopy⟩)
    · rcases secondFace with ⟨secondLocalZ, secondLocalFace, secondBits⟩ |
          (⟨secondGlue, secondGlueEdge, secondEndpoint⟩ |
            ⟨secondOldFace, secondCopy⟩)
      · have hlocalX :
            (⟨firstLocalZ, firstLocalFace⟩ :
                Sigma fun z : P.Z => ZDoubleCylinderFace P z S) =
              ⟨secondLocalZ, secondLocalFace⟩ := by
            simpa [rzFaceX, localFaceX] using hfaceX
        cases hlocalX
        have hvertex :
            localCornerVertex P firstLocalZ S firstLocalFace firstBits =
              localCornerVertex P firstLocalZ S firstLocalFace secondBits := by
          change localFaceZ P S
              ⟨firstLocalZ, firstLocalFace, firstBits⟩ =
            localFaceZ P S
              ⟨firstLocalZ, firstLocalFace, secondBits⟩ at hfaceZ
          rw [localFaceZ_eq_corner, localFaceZ_eq_corner] at hfaceZ
          exact eq_of_heq (Sigma.mk.inj_iff.mp hfaceZ).2
        have hbits := localCornerVertex_injective
          P firstLocalZ S firstLocalFace hvertex
        cases hbits
        rfl
      · simp [rzFaceX, localFaceX, glueFaceX] at hfaceX
      · simp [rzFaceX, localFaceX, oldXFaceX] at hfaceX
    · rcases secondFace with ⟨secondLocalZ, secondLocalFace, secondBits⟩ |
          (⟨secondGlue, secondGlueEdge, secondEndpoint⟩ |
            ⟨secondOldFace, secondCopy⟩)
      · simp [rzFaceX, localFaceX, glueFaceX] at hfaceX
      · have hglueX :
            (⟨firstGlue.1.1, firstGlueEdge⟩ :
                Sigma fun q : P.Q =>
                  QDoubleCylinderEdge (transposePresentation P) q S) =
              ⟨secondGlue.1.1, secondGlueEdge⟩ := by
            simpa [rzFaceX, glueFaceX] using hfaceX
        have hqtag : firstGlue.1.1 = secondGlue.1.1 :=
          congrArg Sigma.fst hglueX
        have hzsigma :
            (⟨firstGlue.1.2,
                glueCornerVertex P A S firstGlue firstGlueEdge firstEndpoint⟩ :
                Sigma fun z : P.Z => ZDoubleCylinderVertex P z S) =
              ⟨secondGlue.1.2,
                glueCornerVertex P A S secondGlue secondGlueEdge secondEndpoint⟩ := by
            simpa [rzFaceZ, glueFaceZ, glueCornerVertex] using hfaceZ
        have hztag : firstGlue.1.2 = secondGlue.1.2 :=
          congrArg Sigma.fst hzsigma
        have hglue : firstGlue = secondGlue := by
          apply Subtype.ext
          exact Prod.ext hqtag hztag
        subst secondGlue
        have hedge : firstGlueEdge = secondGlueEdge :=
          eq_of_heq (Sigma.mk.inj_iff.mp hglueX).2
        subst secondGlueEdge
        have hvertex :
            glueCornerVertex P A S firstGlue firstGlueEdge firstEndpoint =
              glueCornerVertex P A S firstGlue firstGlueEdge secondEndpoint :=
          eq_of_heq (Sigma.mk.inj_iff.mp hzsigma).2
        have hendpoint := glueCornerVertex_injective
          P A S firstGlue firstGlueEdge hvertex
        cases hendpoint
        rfl
      · simp [rzFaceX, glueFaceX, oldXFaceX] at hfaceX
    · rcases secondFace with ⟨secondLocalZ, secondLocalFace, secondBits⟩ |
          (⟨secondGlue, secondGlueEdge, secondEndpoint⟩ |
            ⟨secondOldFace, secondCopy⟩)
      · simp [rzFaceX, localFaceX, oldXFaceX] at hfaceX
      · simp [rzFaceX, glueFaceX, oldXFaceX] at hfaceX
      · have hxcopy :
            (P.faceX firstOldFace, firstCopy) =
              (P.faceX secondOldFace, secondCopy) := by
            simpa [rzFaceX, oldXFaceX] using hfaceX
        have hx : P.faceX firstOldFace = P.faceX secondOldFace :=
          congrArg Prod.fst hxcopy
        have hcopy : firstCopy = secondCopy := congrArg Prod.snd hxcopy
        have hz : P.faceZ firstOldFace = P.faceZ secondOldFace := by
          have hsigma :
              (⟨P.faceZ firstOldFace,
                  (firstCopy, Sum.inl (xStarFaceZVertex
                    (transposePresentation P) (P.faceZ firstOldFace)
                      (oldFaceInZStar P firstOldFace)))⟩ :
                    Sigma fun z : P.Z => ZDoubleCylinderVertex P z S) =
                ⟨P.faceZ secondOldFace,
                  (secondCopy, Sum.inl (xStarFaceZVertex
                    (transposePresentation P) (P.faceZ secondOldFace)
                      (oldFaceInZStar P secondOldFace)))⟩ := by
            simpa [rzFaceZ, oldXFaceZ] using hfaceZ
          exact congrArg Sigma.fst hsigma
        have hface : firstOldFace = secondOldFace :=
          R.faceXZ_injective (Prod.ext hx hz)
        subst secondOldFace
        subst secondCopy
        rfl
end QEC.Coding.BDL26RZLocalReplacement
