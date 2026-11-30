-- Prove2me | solution 1 for QEC.Locality.exists_erasureRecovery_of_fixedGeneratorOuterBoundary_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T17:26:18.497325+00:00
-- url     : https://prove2.me/submissions/83bfa47c-a328-4a61-8ed6-5b217e0f7c94

import Definitions.hex_dd.hex_7d.Def_QEC_Locality_CorrectableRegions_TwoCorrectableRegionsDimension
import Definitions.hex_77.hex_bf.Def_QEC_Coding_Stabilizer_FixedGeneratorInteraction
import Definitions.hex_b9.hex_d8.Def_QEC_Locality_CorrectableRegions_CorrectableRegionClosure
import Theorems.hex_4f.hex_f4.Thm_QEC_Locality_support_restrictBinaryTo_subset
import Theorems.hex_91.hex_48.Thm_QEC_Locality_commutes_of_disjoint_support
import Theorems.hex_fa.hex_e4.Thm_QEC_Locality_restrictBinaryTo_vector_add_of_support_subset_union
import Theorems.hex_42.hex_8e.Thm_QEC_Locality_symplecticForm_add_right
import Theorems.hex_68.hex_d6.Thm_QEC_Locality_exists_cleanedOutside_of_erasure_correctable
import Theorems.hex_7c.hex_a6.Thm_QEC_Locality_inBinaryNormalizer_restrictBinaryTo_of_no_cross_edge
import Theorems.hex_a7.hex_b3.Thm_QEC_Locality_inGeneratedGroupUpToSign_restrictBinaryTo_of_subset_erasure_correctable
import Theorems.hex_c1.hex_ff.Thm_QEC_Locality_fixedGeneratorNoCrossEdge_sdiff_compl_union_of_outerBoundary_subset
import Theorems.hex_78.hex_c1.Thm_QEC_Locality_exists_erasureRecovery_of_localPauli_pair_criterion
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_1b.hex_82.Thm_QEC_Coding_FiniteSymplectic_form_apply
import Theorems.hex_d8.hex_01.Thm_QEC_Coding_FiniteSymplectic_form_isAlt
import Theorems.hex_1c.hex_8f.Thm_QEC_Coding_PauliSymplectic_binaryPauliKrausFamily_operator
import Theorems.hex_53.hex_7a.Thm_QEC_Coding_StabilizerCode_exists_inBinaryNormalizer_not_commutes
import Theorems.hex_4d.hex_a8.Thm_QEC_Coding_StabilizerCode_vector_mem_generatedVectorSubspace_iff
import Theorems.hex_3b.hex_4e.Thm_QEC_Coding_StabilizerCode_vector_mem_orthogonal_iff_inBinaryNormalizer
import Theorems.hex_03.hex_88.Thm_QEC_Locality_support_relative_embeddedLocalPauli_subset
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
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Coding.FiniteSymplectic.form_apply
attribute [local simp] QEC.Coding.PauliSymplectic.binaryPauliKrausFamily_operator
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



set_option autoImplicit false
noncomputable section
open QEC QEC.Locality
open QEC Semantics Coding
open PauliSymplectic
universe u v w
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace QEC.Locality
theorem _root_.solution
    {κ : Type v} [Fintype κ]
    (P : StabilizerCode.BinaryStabilizerPresentation (ι := ι) (κ := κ))
    (U T : FiniteSubsystem ι)
    (recoveryU : QuantumChannel U.complementSystem (Qubit.QubitRegister ι))
    (recoveryT : QuantumChannel T.complementSystem (Qubit.QubitRegister ι))
    (hRecoveryU : Correctable (Qubit.QubitRegister ι) U.complementSystem P.semanticCode
      U.erasureChannelFromRegister recoveryU)
    (hRecoveryT : Correctable (Qubit.QubitRegister ι) T.complementSystem P.semanticCode
      T.erasureChannelFromRegister recoveryT)
    (hBoundary : P.fixedGeneratorOuterBoundary (U.selected : Set ι) ⊆
      (T.selected : Set ι)) :
    ∃ recovery : QuantumChannel (unionSubsystem U T).complementSystem
        (Qubit.QubitRegister ι),
      Correctable (Qubit.QubitRegister ι) (unionSubsystem U T).complementSystem
        P.semanticCode (unionSubsystem U T).erasureChannelFromRegister recovery := by
  apply exists_erasureRecovery_of_localPauli_pair_criterion P (unionSubsystem U T)
  intro p q _ _
  let E := binaryMul (binaryDagger (embeddedLocalPauli (unionSubsystem U T) p))
    (embeddedLocalPauli (unionSubsystem U T) q)
  by_cases hNormalizer : P.code.1.InBinaryNormalizer E
  · left
    by_contra hNotGenerated
    obtain ⟨F, hFNormalizer, hNotCommutes⟩ :=
      StabilizerCode.exists_inBinaryNormalizer_not_commutes P.code.1
        hNormalizer hNotGenerated
    obtain ⟨sT, hsT, outside, hOutsideNormalizer, hOutsideSupport, hCleanT⟩ :=
      exists_cleanedOutside_of_erasure_correctable
        P T recoveryT hRecoveryT F hFNormalizer
    have hSupportParts : support outside ⊆
        (U.selected \ T.selected) ∪ (U.selected ∪ T.selected)ᶜ := by
      intro i hi
      have hiTCompl := hOutsideSupport hi
      have hiNotT : i ∉ T.selected := Finset.mem_compl.mp hiTCompl
      by_cases hiU : i ∈ U.selected
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hiU, hiNotT⟩)
      · apply Finset.mem_union_right
        exact Finset.mem_compl.mpr (by
          intro hiUnion
          rcases Finset.mem_union.mp hiUnion with hiU' | hiT
          · exact hiU hiU'
          · exact hiNotT hiT)
    have hPartsDisjoint : Disjoint (U.selected \ T.selected)
        (U.selected ∪ T.selected)ᶜ := by
      apply Finset.disjoint_left.mpr
      intro i hiLeft hiRight
      exact (Finset.mem_compl.mp hiRight)
        (Finset.mem_union_left T.selected (Finset.mem_sdiff.mp hiLeft).1)
    have hNoCross :=
      fixedGeneratorNoCrossEdge_sdiff_compl_union_of_outerBoundary_subset
        P U.selected T.selected hBoundary
    have hDecompose : outside.vector =
        (restrictBinaryTo (U.selected \ T.selected) outside).vector +
          (restrictBinaryTo (U.selected ∪ T.selected)ᶜ outside).vector :=
      restrictBinaryTo_vector_add_of_support_subset_union
        (U.selected \ T.selected) (U.selected ∪ T.selected)ᶜ outside
          hPartsDisjoint hSupportParts
    obtain ⟨hNormalizerUOnly, _hNormalizerOutsideUnion⟩ :=
      inBinaryNormalizer_restrictBinaryTo_of_no_cross_edge P
        (U.selected \ T.selected) (U.selected ∪ T.selected)ᶜ outside
        hPartsDisjoint hNoCross hDecompose hOutsideNormalizer
    have hGeneratedUOnly :=
      inGeneratedGroupUpToSign_restrictBinaryTo_of_subset_erasure_correctable
        P U (U.selected \ T.selected) Finset.sdiff_subset
          recoveryU hRecoveryU outside hNormalizerUOnly
    have hEOrthogonal : E.vector ∈
        FiniteSymplectic.form.orthogonal P.code.1.generatedVectorSubspace :=
      (StabilizerCode.vector_mem_orthogonal_iff_inBinaryNormalizer P.code.1 E).2
        hNormalizer
    have hEsT : symplecticForm E.vector sT = 0 := by
      change FiniteSymplectic.form E.vector sT = 0
      exact FiniteSymplectic.form_isAlt.isRefl sT E.vector (hEOrthogonal sT hsT)
    have hUOnlyVector :
        (restrictBinaryTo (U.selected \ T.selected) outside).vector ∈
          P.code.1.generatedVectorSubspace :=
      (StabilizerCode.vector_mem_generatedVectorSubspace_iff P.code.1 _).2
        hGeneratedUOnly
    have hEUOnly : symplecticForm E.vector
        (restrictBinaryTo (U.selected \ T.selected) outside).vector = 0 := by
      change FiniteSymplectic.form E.vector
        (restrictBinaryTo (U.selected \ T.selected) outside).vector = 0
      exact FiniteSymplectic.form_isAlt.isRefl
        (restrictBinaryTo (U.selected \ T.selected) outside).vector E.vector
          (hEOrthogonal _ hUOnlyVector)
    have hESupport : support E ⊆ U.selected ∪ T.selected := by
      simpa [E, unionSubsystem] using
        support_relative_embeddedLocalPauli_subset (unionSubsystem U T) p q
    have hOutsideUnionSupport :
        support (restrictBinaryTo (U.selected ∪ T.selected)ᶜ outside) ⊆
          (U.selected ∪ T.selected)ᶜ :=
      support_restrictBinaryTo_subset _ _
    have hSupportDisjoint : Disjoint (support E)
        (support (restrictBinaryTo (U.selected ∪ T.selected)ᶜ outside)) := by
      apply Finset.disjoint_left.mpr
      intro i hiE hiOutside
      exact (Finset.mem_compl.mp (hOutsideUnionSupport hiOutside)) (hESupport hiE)
    have hEOutsideUnion : Commutes E
        (restrictBinaryTo (U.selected ∪ T.selected)ᶜ outside) :=
      commutes_of_disjoint_support E _ hSupportDisjoint
    have hCommutesF : Commutes E F := by
      change symplecticForm E.vector F.vector = 0
      rw [hCleanT, symplecticForm_add_right, hDecompose,
        symplecticForm_add_right, hEsT, hEUOnly]
      change 0 + (0 + symplecticForm E.vector
        (restrictBinaryTo (U.selected ∪ T.selected)ᶜ outside).vector) = 0
      simpa [Commutes] using hEOutsideUnion
    exact hNotCommutes hCommutesF
  · exact Or.inr hNormalizer
end QEC.Locality
