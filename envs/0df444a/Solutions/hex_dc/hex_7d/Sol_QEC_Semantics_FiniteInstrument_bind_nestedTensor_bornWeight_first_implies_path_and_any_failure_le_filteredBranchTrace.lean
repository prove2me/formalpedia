-- Prove2me | solution 1 for QEC.Semantics.FiniteInstrument.bind_nestedTensor_bornWeight_first_implies_path_and_any_failure_le_filteredBranchTrace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T20:26:19.959195+00:00
-- url     : https://prove2.me/submissions/af30dfed-60a4-45f7-bf18-8f1f90cd94d0

import Definitions.hex_1a.hex_62.Def_QEC_Semantics_Instruments_Branches_BranchOperatorLinear
import Definitions.hex_ab.hex_2b.Def_QEC_Semantics_Instruments_NestedTensor_FilteredMarginalBranchOperator
import Definitions.hex_6d.hex_81.Def_QEC_Semantics_Instruments_Sequential_FilteredBranchOperator
import Definitions.hex_a3.hex_64.Def_QEC_Semantics_Instruments_Sequential_NestedFilteredMarginalBranchOperator
import Theorems.hex_5d.hex_da.Thm_QEC_Semantics_FiniteInstrument_bindNestedFilteredCoordinateOperator_eq_filteredBranchOperatorSum
import Theorems.hex_96.hex_98.Thm_QEC_Semantics_FiniteInstrument_bindNestedFilteredCoordinateOperator_trace_re_eq_bornWeight_sum
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_15.hex_1b.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_apply
import Theorems.hex_66.hex_69.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_toOperator
import Theorems.hex_34.hex_06.Thm_QEC_Semantics_DensityOperator_tensorDensity_toOperator
import Theorems.hex_60.hex_51.Thm_QEC_Semantics_FiniteInstrument_bornWeight_nonneg
import Theorems.hex_bc.hex_59.Thm_QEC_Semantics_FiniteInstrument_branchOperator_zero
import Theorems.hex_d6.hex_5e.Thm_QEC_Semantics_FiniteInstrument_conditionalDensity_toOperator
import Theorems.hex_32.hex_2f.Thm_QEC_Semantics_FiniteInstrument_fixedDensityReplacementSwap_apply_tmul
import Theorems.hex_4b.hex_6e.Thm_QEC_Semantics_FiniteInstrument_leftMarginal_tensorDensity
import Theorems.hex_0d.hex_a6.Thm_QEC_Semantics_FiniteInstrument_mem_tensorPowerAcceptedIndices
import Theorems.hex_14.hex_c8.Thm_QEC_Semantics_FiniteInstrument_mem_tensorPowerObservedAcceptedIndices
import Theorems.hex_b0.hex_2e.Thm_QEC_Semantics_FiniteInstrument_partialTraceRightRaw_mapDensity_tensorDensity
import Theorems.hex_96.hex_99.Thm_QEC_Semantics_FiniteInstrument_rawBranchOperator_apply
import Theorems.hex_72.hex_3e.Thm_QEC_Semantics_FiniteInstrument_tensorPowerBasis_succ_apply
import Theorems.hex_af.hex_96.Thm_QEC_Semantics_FiniteInstrument_tensorPowerBasis_zero_apply
import Theorems.hex_55.hex_52.Thm_QEC_Semantics_FiniteInstrument_tensorPowerInputMarginal_productInput
import Theorems.hex_1a.hex_d4.Thm_QEC_Semantics_FiniteInstrument_tensorPowerQubitBitstringEquiv_apply
import Theorems.hex_e6.hex_69.Thm_QEC_Semantics_FiniteInstrument_tensorPowerQubitBitstringEquiv_symm_at
import Theorems.hex_16.hex_91.Thm_QEC_Semantics_FiniteInstrument_tensorPowerQubitRegisterTransport_apply_basis
import Theorems.hex_f7.hex_9d.Thm_QEC_Semantics_FiniteInstrument_tensorPowerQubitRegisterTransport_symm_apply_basis
import Theorems.hex_7f.hex_d5.Thm_QEC_Semantics_FiniteInstrument_tensorPowerSelectedPartialTraceChannel_apply
import Theorems.hex_ba.hex_68.Thm_QEC_Semantics_FiniteInstrument_tensorPowerSelectedRegisterReindex_apply_basis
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
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_apply
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_toOperator
attribute [local simp] QEC.Semantics.DensityOperator.tensorDensity_toOperator
attribute [local simp] QEC.Semantics.FiniteInstrument.branchOperator_zero
attribute [local simp] QEC.Semantics.FiniteInstrument.conditionalDensity_toOperator
attribute [local simp] QEC.Semantics.FiniteInstrument.fixedDensityReplacementSwap_apply_tmul
attribute [local simp] QEC.Semantics.FiniteInstrument.leftMarginal_tensorDensity
attribute [local simp] QEC.Semantics.FiniteInstrument.mem_tensorPowerAcceptedIndices
attribute [local simp] QEC.Semantics.FiniteInstrument.mem_tensorPowerObservedAcceptedIndices
attribute [local simp] QEC.Semantics.FiniteInstrument.partialTraceRightRaw_mapDensity_tensorDensity
attribute [local simp] QEC.Semantics.FiniteInstrument.rawBranchOperator_apply
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerBasis_succ_apply
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerBasis_zero_apply
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerInputMarginal_productInput
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerQubitBitstringEquiv_apply
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerQubitBitstringEquiv_symm_at
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerQubitRegisterTransport_apply_basis
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerQubitRegisterTransport_symm_apply_basis
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerSelectedPartialTraceChannel_apply
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerSelectedRegisterReindex_apply_basis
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
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator



set_option autoImplicit false
universe u v w x y
open QEC
open QEC.Semantics
open Classical
open scoped BigOperators
noncomputable section
open QEC.Semantics.FiniteInstrument
variable {kappa : Type v} [Fintype kappa]
variable {Omega : Type w} [Fintype Omega]
variable {kappaTwo : Type x} [Fintype kappaTwo]
variable {Xi : Type y} [Fintype Xi]
variable {H K L : Type u}
variable [NormedAddCommGroup H] [InnerProductSpace Complex H] [FiniteQuantumSystem H]
variable [NormedAddCommGroup K] [InnerProductSpace Complex K] [FiniteQuantumSystem K]
variable [NormedAddCommGroup L] [InnerProductSpace Complex L] [FiniteQuantumSystem L]
namespace QEC.Semantics.FiniteInstrument
theorem _root_.solution
    (branches depth : Nat)
    (I : FiniteInstrument kappa Omega H
      (nestedTensorCarrier K branches depth))
    (J : FiniteInstrument kappaTwo Xi K L) (hJ : J.kraus.Complete)
    (globalPredicate : Omega -> Prop) [DecidablePred globalPredicate]
    (pathPredicate : nestedTensorPath branches depth -> Omega -> Prop)
    [∀ path, DecidablePred (pathPredicate path)]
    (secondPredicate : Xi -> Prop) [DecidablePred secondPredicate]
    (hglobal : ∀ outcome path,
      globalPredicate outcome -> pathPredicate path outcome)
    (rho : DensityOperator H) :
    (∑ outcome ∈ Finset.univ.filter
        (fun outcome : Sigma fun _ : Omega =>
            nestedTensorHistory Xi branches depth =>
          globalPredicate outcome.1 ∧
            ∃ path : nestedTensorPath branches depth,
              secondPredicate
                (nestedTensorHistoryAt Xi branches depth outcome.2 path)),
      (I.bind (fun _ => nestedTensorPower J branches depth)).bornWeight
        outcome rho) <=
      ∑ path : nestedTensorPath branches depth,
        Complex.re (LinearMap.trace Complex L
          (filteredBranchOperatorSum J secondPredicate
            (nestedFilteredPredecessorCoordinateOperator branches depth I
              (pathPredicate path) path rho.toOperator))) := by
  classical
  rw [Finset.sum_filter]
  calc
    (∑ outcome : Sigma fun _ : Omega =>
          nestedTensorHistory Xi branches depth,
        if globalPredicate outcome.1 ∧
            (∃ path : nestedTensorPath branches depth,
              secondPredicate
                (nestedTensorHistoryAt Xi branches depth outcome.2 path)) then
          (I.bind (fun _ => nestedTensorPower J branches depth)).bornWeight
            outcome rho
        else 0) <=
        ∑ outcome : Sigma fun _ : Omega =>
            nestedTensorHistory Xi branches depth,
          ∑ path : nestedTensorPath branches depth,
            if pathPredicate path outcome.1 ∧
                secondPredicate
                  (nestedTensorHistoryAt Xi branches depth outcome.2 path) then
              (I.bind (fun _ => nestedTensorPower J branches depth)).bornWeight
                outcome rho
            else 0 := by
      apply Finset.sum_le_sum
      intro outcome _
      by_cases hfailure : globalPredicate outcome.1 ∧
          ∃ path : nestedTensorPath branches depth,
            secondPredicate
              (nestedTensorHistoryAt Xi branches depth outcome.2 path)
      · rw [if_pos hfailure]
        obtain ⟨hfirst, path, hpath⟩ := hfailure
        have hselected : pathPredicate path outcome.1 :=
          hglobal outcome.1 path hfirst
        simpa [hselected, hpath] using
          (Finset.single_le_sum
            (s := (Finset.univ : Finset
              (nestedTensorPath branches depth)))
            (f := fun other : nestedTensorPath branches depth =>
              if pathPredicate other outcome.1 ∧
                  secondPredicate
                    (nestedTensorHistoryAt Xi branches depth outcome.2 other) then
                (I.bind (fun _ => nestedTensorPower J branches depth)).bornWeight
                  outcome rho
              else 0)
            (fun other _ => by
              by_cases hother : pathPredicate other outcome.1 ∧
                  secondPredicate
                    (nestedTensorHistoryAt Xi branches depth outcome.2 other)
              · simpa [hother] using
                  (I.bind
                    (fun _ => nestedTensorPower J branches depth)).bornWeight_nonneg
                      outcome rho
              · simp [hother])
            (Finset.mem_univ path))
      · rw [if_neg hfailure]
        exact Finset.sum_nonneg fun path _ => by
          by_cases hpath : pathPredicate path outcome.1 ∧
              secondPredicate
                (nestedTensorHistoryAt Xi branches depth outcome.2 path)
          · simpa [hpath] using
              (I.bind
                (fun _ => nestedTensorPower J branches depth)).bornWeight_nonneg
                  outcome rho
          · simp [hpath]
    _ = ∑ path : nestedTensorPath branches depth,
        ∑ outcome : Sigma fun _ : Omega =>
            nestedTensorHistory Xi branches depth,
          if pathPredicate path outcome.1 ∧
              secondPredicate
                (nestedTensorHistoryAt Xi branches depth outcome.2 path) then
            (I.bind (fun _ => nestedTensorPower J branches depth)).bornWeight
              outcome rho
          else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ path : nestedTensorPath branches depth,
        Complex.re (LinearMap.trace Complex L
          (bindNestedFilteredCoordinateOperator branches depth I J
            (pathPredicate path) secondPredicate path rho.toOperator)) := by
      apply Finset.sum_congr rfl
      intro path _
      exact
        (bindNestedFilteredCoordinateOperator_trace_re_eq_bornWeight_sum
          branches depth I J (pathPredicate path) secondPredicate path rho).symm
    _ = ∑ path : nestedTensorPath branches depth,
        Complex.re (LinearMap.trace Complex L
          (filteredBranchOperatorSum J secondPredicate
            (nestedFilteredPredecessorCoordinateOperator branches depth I
              (pathPredicate path) path rho.toOperator))) := by
      apply Finset.sum_congr rfl
      intro path _
      rw [bindNestedFilteredCoordinateOperator_eq_filteredBranchOperatorSum
        branches depth I J hJ (pathPredicate path) secondPredicate path
          rho.toOperator]
end QEC.Semantics.FiniteInstrument
