-- Prove2me | solution 1 for QEC.Semantics.FiniteInstrument.tensorPowerSelectedPartialTraceChannel_matrixUnitExpansion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T14:08:47.432594+00:00
-- url     : https://prove2.me/submissions/70bff192-51a4-45d9-9e32-c378b8a981ce

import Definitions.hex_1e.hex_f9.Def_QEC_Semantics_Instruments_Selection_SelectedSubsystem
import Definitions.hex_99.hex_6c.Def_QEC_Semantics_ErrorCorrection_QuditSubsystem
import Definitions.hex_29.hex_c7.Def_QEC_Semantics_Instruments_Selection_SelectedSubsystemOperator
import Theorems.hex_ef.hex_57.Thm_QEC_Semantics_FiniteInstrument_tensorPowerSelectedHistoryBitstringEquiv_apply_fst
import Theorems.hex_59.hex_c9.Thm_QEC_Semantics_FiniteInstrument_tensorPowerSelectedHistoryBitstringEquiv_apply_snd
import Theorems.hex_2d.hex_53.Thm_QEC_Semantics_FiniteInstrument_tensorPowerSelectedOutputBitstring_equiv_symm
import Theorems.hex_16.hex_6a.Thm_QEC_Semantics_FiniteInstrument_tensorPowerSelectedComplementBitstring_equiv_symm
import Theorems.hex_6c.hex_2a.Thm_QEC_Semantics_FiniteInstrument_tensorPowerSelectedPartialTraceChannel_rankOne_basis
import Theorems.hex_d6.hex_5e.Thm_QEC_Semantics_FiniteInstrument_conditionalDensity_toOperator
import Theorems.hex_0d.hex_a6.Thm_QEC_Semantics_FiniteInstrument_mem_tensorPowerAcceptedIndices
import Theorems.hex_14.hex_c8.Thm_QEC_Semantics_FiniteInstrument_mem_tensorPowerObservedAcceptedIndices
import Theorems.hex_72.hex_3e.Thm_QEC_Semantics_FiniteInstrument_tensorPowerBasis_succ_apply
import Theorems.hex_af.hex_96.Thm_QEC_Semantics_FiniteInstrument_tensorPowerBasis_zero_apply
import Theorems.hex_1a.hex_d4.Thm_QEC_Semantics_FiniteInstrument_tensorPowerQubitBitstringEquiv_apply
import Theorems.hex_16.hex_91.Thm_QEC_Semantics_FiniteInstrument_tensorPowerQubitRegisterTransport_apply_basis
import Theorems.hex_7f.hex_d5.Thm_QEC_Semantics_FiniteInstrument_tensorPowerSelectedPartialTraceChannel_apply
import Theorems.hex_ba.hex_68.Thm_QEC_Semantics_FiniteInstrument_tensorPowerSelectedRegisterReindex_apply_basis
import Theorems.hex_e1.hex_98.Thm_QEC_Semantics_FiniteSubsystem_card_complementCoordinates
import Theorems.hex_9a.hex_13.Thm_QEC_Semantics_FiniteSubsystem_card_selectedCoordinates
import Theorems.hex_0f.hex_78.Thm_QEC_Semantics_FiniteSubsystem_extendLocal_apply_localEmbedding
import Theorems.hex_09.hex_f3.Thm_QEC_Semantics_FiniteSubsystem_localEmbedding_apply
import Theorems.hex_66.hex_50.Thm_QEC_Semantics_FiniteSubsystem_selectedPartialTrace_toLinearMap
import Theorems.hex_9b.hex_1a.Thm_QEC_Semantics_QuantumChannel_comp_apply
import Theorems.hex_e5.hex_80.Thm_QEC_Semantics_QuantumChannel_id_apply
import Theorems.hex_55.hex_bb.Thm_QEC_Semantics_Qubit_localXSupport_apply
import Theorems.hex_b3.hex_00.Thm_QEC_Semantics_Qubit_localZSupport_apply
import Theorems.hex_a9.hex_33.Thm_QEC_Semantics_QuditSubsystem_additionalRetainedFactorSwap_apply_tmul
import Theorems.hex_9b.hex_ca.Thm_QEC_Semantics_QuditSubsystem_operator_eq_sum_rankOne_basis
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] QEC.Semantics.FiniteInstrument.conditionalDensity_toOperator
attribute [local simp] QEC.Semantics.FiniteInstrument.mem_tensorPowerAcceptedIndices
attribute [local simp] QEC.Semantics.FiniteInstrument.mem_tensorPowerObservedAcceptedIndices
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerBasis_succ_apply
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerBasis_zero_apply
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerQubitBitstringEquiv_apply
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerQubitRegisterTransport_apply_basis
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerSelectedPartialTraceChannel_apply
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerSelectedRegisterReindex_apply_basis
attribute [local simp] QEC.Semantics.FiniteSubsystem.card_complementCoordinates
attribute [local simp] QEC.Semantics.FiniteSubsystem.card_selectedCoordinates
attribute [local simp] QEC.Semantics.FiniteSubsystem.extendLocal_apply_localEmbedding
attribute [local simp] QEC.Semantics.FiniteSubsystem.localEmbedding_apply
attribute [local simp] QEC.Semantics.FiniteSubsystem.selectedPartialTrace_toLinearMap
attribute [local simp] QEC.Semantics.QuantumChannel.comp_apply
attribute [local simp] QEC.Semantics.QuantumChannel.id_apply
attribute [local simp] QEC.Semantics.Qubit.localXSupport_apply
attribute [local simp] QEC.Semantics.Qubit.localZSupport_apply
attribute [local simp] QEC.Semantics.QuditSubsystem.additionalRetainedFactorSwap_apply_tmul
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator


attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerSelectedHistoryBitstringEquiv_apply_fst
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerSelectedHistoryBitstringEquiv_apply_snd
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerSelectedOutputBitstring_equiv_symm
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerSelectedComplementBitstring_equiv_symm

set_option autoImplicit false
universe u v
open QEC
open QEC.Semantics
open Classical
open scoped TensorProduct
noncomputable section
open QEC.Semantics.FiniteInstrument
namespace QEC.Semantics.FiniteInstrument
theorem _root_.solution
    {α : Type v} (accepts : α → Prop) [DecidablePred accepts]
    (attempts : Nat) (observedHistory : tensorPowerHistory α attempts)
    (required : Nat)
    (hrequired : required ≤
      (tensorPowerAcceptedIndices accepts attempts observedHistory).card)
    (ι : Type u) [Fintype ι] [DecidableEq ι]
    (A : Operator (tensorPowerCarrier (Qubit.QubitRegister ι) attempts)) :
    tensorPowerSelectedPartialTraceChannel accepts attempts observedHistory
        required hrequired ι A =
      ∑ right : tensorPowerHistory (Qubit.Bitstring ι) attempts,
        ∑ left : tensorPowerHistory (Qubit.Bitstring ι) attempts,
          (inner Complex
              (tensorPowerBasis
                (EuclideanSpace.basisFun (Qubit.Bitstring ι) Complex)
                attempts left)
              (A
                (tensorPowerBasis
                  (EuclideanSpace.basisFun (Qubit.Bitstring ι) Complex)
                  attempts right)) *
            inner Complex
              (EuclideanSpace.basisFun
                (Qubit.Bitstring
                  (tensorPowerSelectedSubsystem accepts attempts observedHistory
                    required hrequired ι).ComplementCoordinates)
                Complex
                (tensorPowerSelectedComplementBitstring accepts attempts
                  observedHistory required hrequired ι right))
              (EuclideanSpace.basisFun
                (Qubit.Bitstring
                  (tensorPowerSelectedSubsystem accepts attempts observedHistory
                    required hrequired ι).ComplementCoordinates)
                Complex
                (tensorPowerSelectedComplementBitstring accepts attempts
                  observedHistory required hrequired ι left))) •
            (InnerProductSpace.rankOne Complex
              (EuclideanSpace.basisFun (Qubit.Bitstring (Fin required × ι)) Complex
                (tensorPowerSelectedOutputBitstring accepts attempts observedHistory
                  required hrequired ι left))
              (EuclideanSpace.basisFun (Qubit.Bitstring (Fin required × ι)) Complex
                (tensorPowerSelectedOutputBitstring accepts attempts observedHistory
                  required hrequired ι right))).toLinearMap := by
  let inputBasis :=
    tensorPowerBasis (EuclideanSpace.basisFun (Qubit.Bitstring ι) Complex) attempts
  have hExpand :
      A = ∑ right : tensorPowerHistory (Qubit.Bitstring ι) attempts,
        ∑ left : tensorPowerHistory (Qubit.Bitstring ι) attempts,
          inner Complex (inputBasis left) (A (inputBasis right)) •
            (InnerProductSpace.rankOne Complex
              (inputBasis left) (inputBasis right)).toLinearMap := by
    calc
      A = ∑ right : tensorPowerHistory (Qubit.Bitstring ι) attempts,
          (InnerProductSpace.rankOne Complex
            (A (inputBasis right)) (inputBasis right)).toLinearMap :=
        QuditSubsystem.operator_eq_sum_rankOne_basis _ inputBasis A
      _ = ∑ right : tensorPowerHistory (Qubit.Bitstring ι) attempts,
          ∑ left : tensorPowerHistory (Qubit.Bitstring ι) attempts,
            inner Complex (inputBasis left) (A (inputBasis right)) •
              (InnerProductSpace.rankOne Complex
                (inputBasis left) (inputBasis right)).toLinearMap := by
        apply Finset.sum_congr rfl
        intro right _
        ext vector
        simp only [LinearMap.sum_apply, LinearMap.smul_apply]
        change
          inner Complex (inputBasis right) vector • A (inputBasis right) =
            ∑ left,
              inner Complex (inputBasis left) (A (inputBasis right)) •
                (inner Complex (inputBasis right) vector • inputBasis left)
        calc
          inner Complex (inputBasis right) vector • A (inputBasis right) =
              inner Complex (inputBasis right) vector •
                ∑ left,
                  inner Complex (inputBasis left) (A (inputBasis right)) •
                    inputBasis left := by
            rw [inputBasis.sum_repr']
          _ = ∑ left,
              inner Complex (inputBasis left) (A (inputBasis right)) •
                (inner Complex (inputBasis right) vector • inputBasis left) := by
            rw [Finset.smul_sum]
            apply Finset.sum_congr rfl
            intro left _
            simp [smul_smul, mul_comm]
  conv_lhs => rw [hExpand]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro right _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro left _
  rw [map_smul,
    tensorPowerSelectedPartialTraceChannel_rankOne_basis]
  simp only [smul_smul]
  rfl
end QEC.Semantics.FiniteInstrument
