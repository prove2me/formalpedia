-- Prove2me | solution 1 for QEC.Bounds.BPTCommutingProjectorModel.partialTraceRightRaw_rankOne_eq_inner_smul_of_left_scalar_compression
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T07:30:41.442263+00:00
-- url     : https://prove2.me/submissions/a4a86884-762b-43cc-9bd8-e0e7d5fb158f

import Definitions.hex_e4.hex_c4.Def_QEC_Bounds_BPTDisentangling_NoCloning_ScalarCompression_Transport
import Definitions.hex_0c.hex_38.Def_QEC_Bounds_BPTDisentangling_NoCloning_PartialTrace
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
import Theorems.hex_ba.hex_db.Thm_QEC_Semantics_FiniteMatrixEntropy_partialTraceRightRaw_trace_pairing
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
import Theorems.hex_4b.hex_24.Thm_QEC_Semantics_QuditSubsystem_trace_comp_rankOne
import Theorems.hex_ff.hex_eb.Thm_QEC_Semantics_QuditSubsystem_trace_rankOne_comp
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



set_option autoImplicit false
noncomputable section
open QEC
open QEC.Bounds
open Classical
open scoped BigOperators ComplexOrder TensorProduct
universe u v
open QEC.Bounds.BPTCommutingProjectorModel
variable {L : BPTQuditLattice} {kappa : Type v} [Fintype kappa]
namespace QEC.Bounds.BPTCommutingProjectorModel
theorem _root_.solution
    {N C : Type u}
    [NormedAddCommGroup N] [InnerProductSpace Complex N] [Semantics.FiniteQuantumSystem N]
    [NormedAddCommGroup C] [InnerProductSpace Complex C] [Semantics.FiniteQuantumSystem C]
    (P : Semantics.Operator (Semantics.CompositeSystem N C))
    (hP : P.IsSymmetricProjection)
    (hscalar : ∀ X : Semantics.Operator N, ∃ scalar : Complex,
      P * TensorProduct.map X (1 : Semantics.Operator C) * P = scalar • P)
    (x y : Semantics.CompositeSystem N C)
    (hx : P x = x) (hy : P y = y) (hnorm : inner Complex x x = 1) :
    Semantics.partialTraceRightRaw N C
      (InnerProductSpace.rankOne Complex x y).toLinearMap =
      (inner Complex y x) • Semantics.partialTraceRightRaw N C
        (InnerProductSpace.rankOne Complex x x).toLinearMap := by
  let b : OrthonormalBasis (ULift.{u} (Fin (Module.finrank Complex C))) Complex C :=
    (stdOrthonormalBasis Complex C).reindex Equiv.ulift.symm
  apply LinearMap.ext
  intro v
  apply ext_inner_left Complex
  intro u
  let X : Semantics.Operator N := (InnerProductSpace.rankOne Complex v u).toLinearMap
  let E : Semantics.Operator (Semantics.CompositeSystem N C) :=
    TensorProduct.map X (1 : Semantics.Operator C)
  rcases hscalar X with ⟨scalar, hcompression⟩
  have hself : LinearMap.adjoint P = P :=
    (LinearMap.isSymmetric_iff_isSelfAdjoint P).mp hP.isSymmetric
  have hmatrix (z w : Semantics.CompositeSystem N C) (hz : P z = z) (hw : P w = w) :
      inner Complex w (E z) = scalar * inner Complex w z := by
    calc
      inner Complex w (E z) = inner Complex (P w) (E (P z)) := by rw [hw, hz]
      _ = inner Complex w (P (E (P z))) := by
        rw [← LinearMap.adjoint_inner_right P w (E (P z)), hself]
      _ = inner Complex w ((P * E * P) z) := by rfl
      _ = inner Complex w ((scalar • P) z) := by
        rw [hcompression]
      _ = scalar * inner Complex w z := by
        rw [LinearMap.smul_apply, hz, inner_smul_right]
  have hscalar_eq : scalar = inner Complex x (E x) := by
    calc
      scalar = scalar * inner Complex x x := by rw [hnorm, mul_one]
      _ = inner Complex x (E x) := (hmatrix x x hx hx).symm
  have htrace_x : LinearMap.trace Complex N
      ((Semantics.partialTraceRightRaw N C
        (InnerProductSpace.rankOne Complex x x).toLinearMap).comp X) =
      inner Complex x (E x) := by
    calc
      LinearMap.trace Complex N
          ((Semantics.partialTraceRightRaw N C
            (InnerProductSpace.rankOne Complex x x).toLinearMap).comp X) =
          LinearMap.trace Complex (Semantics.CompositeSystem N C)
            ((InnerProductSpace.rankOne Complex x x).toLinearMap.comp E) := by
              exact Semantics.FiniteMatrixEntropy.partialTraceRightRaw_trace_pairing
                  b (InnerProductSpace.rankOne Complex x x).toLinearMap X
      _ = inner Complex x (E x) :=
        Semantics.QuditSubsystem.trace_rankOne_comp E x x
  calc
    inner Complex u
        (Semantics.partialTraceRightRaw N C
          (InnerProductSpace.rankOne Complex x y).toLinearMap v) =
        LinearMap.trace Complex N
          ((Semantics.partialTraceRightRaw N C
            (InnerProductSpace.rankOne Complex x y).toLinearMap).comp X) := by
              simpa [X] using
                (Semantics.QuditSubsystem.trace_comp_rankOne
                  (Semantics.partialTraceRightRaw N C
                    (InnerProductSpace.rankOne Complex x y).toLinearMap) v u).symm
    _ = LinearMap.trace Complex (Semantics.CompositeSystem N C)
        ((InnerProductSpace.rankOne Complex x y).toLinearMap.comp E) := by
          exact Semantics.FiniteMatrixEntropy.partialTraceRightRaw_trace_pairing
              b (InnerProductSpace.rankOne Complex x y).toLinearMap X
    _ = inner Complex y (E x) :=
      Semantics.QuditSubsystem.trace_rankOne_comp E x y
    _ = scalar * inner Complex y x := hmatrix x y hx hy
    _ = (inner Complex y x) * inner Complex x (E x) := by
      rw [← hscalar_eq]
      ring
    _ = (inner Complex y x) * LinearMap.trace Complex N
        ((Semantics.partialTraceRightRaw N C
          (InnerProductSpace.rankOne Complex x x).toLinearMap).comp X) := by
            rw [htrace_x]
    _ = LinearMap.trace Complex N
        (((inner Complex y x) • Semantics.partialTraceRightRaw N C
          (InnerProductSpace.rankOne Complex x x).toLinearMap).comp X) := by
            simp [LinearMap.smul_comp, smul_eq_mul]
    _ = inner Complex u
        (((inner Complex y x) • Semantics.partialTraceRightRaw N C
          (InnerProductSpace.rankOne Complex x x).toLinearMap) v) := by
            simpa [X] using
              Semantics.QuditSubsystem.trace_comp_rankOne
                ((inner Complex y x) • Semantics.partialTraceRightRaw N C
                  (InnerProductSpace.rankOne Complex x x).toLinearMap) v u
end QEC.Bounds.BPTCommutingProjectorModel
