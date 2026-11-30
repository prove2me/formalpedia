-- Prove2me | solution 1 for QEC.Distillation.OneQubitMagic.hResourceTransport_hMagicState
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T14:07:01.721952+00:00
-- url     : https://prove2.me/submissions/c7471b9b-febb-45ef-be5c-960149006686

import Definitions.hex_bd.hex_46.Def_QEC_Distillation_Universality_OneQubitMagic
import Definitions.hex_99.hex_6c.Def_QEC_Semantics_ErrorCorrection_QuditSubsystem
import Definitions.hex_19.hex_53.Def_QEC_Distillation_Universality_HResourcePhase
import Theorems.hex_15.hex_1f.Thm_QEC_Distillation_OneQubitMagic_sourceHDensity_toOperator
import Theorems.hex_76.hex_46.Thm_QEC_Distillation_OneQubitMagic_hMagicState_eq_sourceHDensity
import Theorems.hex_11.hex_af.Thm_QEC_Distillation_OneQubitMagic_hResourceTransport_apply
import Theorems.hex_2a.hex_ec.Thm_QEC_Distillation_OneQubitMagic_hResourceTransport_sourceHState
import Theorems.hex_7a.hex_6d.Thm_QEC_Distillation_OneQubitMagic_hadamard_conj_one
import Theorems.hex_0d.hex_ec.Thm_QEC_Distillation_OneQubitMagic_phaseShiftLinearEquiv_apply
import Theorems.hex_11.hex_36.Thm_QEC_Distillation_OneQubitMagic_phaseShiftLinearEquiv_symm_apply
import Theorems.hex_c6.hex_d9.Thm_QEC_Distillation_OneQubitMagic_phaseShiftTransport_apply
import Theorems.hex_bd.hex_69.Thm_QEC_Distillation_OneQubitMagic_phase_conj_one
import Theorems.hex_15.hex_1b.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_apply
import Theorems.hex_66.hex_69.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_toOperator
import Theorems.hex_9b.hex_1a.Thm_QEC_Semantics_QuantumChannel_comp_apply
import Theorems.hex_e5.hex_80.Thm_QEC_Semantics_QuantumChannel_id_apply
import Theorems.hex_55.hex_bb.Thm_QEC_Semantics_Qubit_localXSupport_apply
import Theorems.hex_b3.hex_00.Thm_QEC_Semantics_Qubit_localZSupport_apply
import Theorems.hex_a9.hex_33.Thm_QEC_Semantics_QuditSubsystem_additionalRetainedFactorSwap_apply_tmul
import Theorems.hex_d4.hex_69.Thm_QEC_Semantics_QuditSubsystem_conjOperator_rankOne
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] QEC.Distillation.OneQubitMagic.hadamard_conj_one
attribute [local simp] QEC.Distillation.OneQubitMagic.phaseShiftLinearEquiv_apply
attribute [local simp] QEC.Distillation.OneQubitMagic.phaseShiftLinearEquiv_symm_apply
attribute [local simp] QEC.Distillation.OneQubitMagic.phaseShiftTransport_apply
attribute [local simp] QEC.Distillation.OneQubitMagic.phase_conj_one
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_apply
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_toOperator
attribute [local simp] QEC.Semantics.QuantumChannel.comp_apply
attribute [local simp] QEC.Semantics.QuantumChannel.id_apply
attribute [local simp] QEC.Semantics.Qubit.localXSupport_apply
attribute [local simp] QEC.Semantics.Qubit.localZSupport_apply
attribute [local simp] QEC.Semantics.QuditSubsystem.additionalRetainedFactorSwap_apply_tmul
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator


attribute [local simp] QEC.Distillation.OneQubitMagic.sourceHDensity_toOperator
attribute [local simp] QEC.Distillation.OneQubitMagic.hResourceTransport_apply
section
noncomputable section
namespace QEC
namespace Distillation
namespace OneQubitMagic
open Semantics Semantics.Qubit
private theorem densityOperator_ext_toOperator
    {rho sigma : DensityOperator QubitSpace}
    (h : rho.toOperator = sigma.toOperator) : rho = sigma := by
  cases rho
  cases sigma
  cases h
  rfl
private theorem rankOne_apply_coordinate
    (u v x : QubitSpace) (b : Fin 2) :
    ((InnerProductSpace.rankOne Complex u v).toLinearMap x) b =
      (inner Complex v x) * u b := by
  change ((InnerProductSpace.rankOne Complex u v) x).ofLp b = _
  rw [InnerProductSpace.rankOne_apply]
  rfl
private theorem rankOne_global_phase
    (z : Complex) (psi : QubitSpace)
    (hz : z * star z = 1) :
    (InnerProductSpace.rankOne Complex (z • psi) (z • psi)).toLinearMap =
      (InnerProductSpace.rankOne Complex psi psi).toLinearMap := by
  ext x b
  rw [rankOne_apply_coordinate, rankOne_apply_coordinate]
  simp only [PiLp.smul_apply, inner_smul_left, smul_eq_mul]
  calc
    (star z * inner Complex psi x) * (z * psi b) =
        (z * star z) * inner Complex psi x * psi b := by ring
    _ = inner Complex psi x * psi b := by rw [hz]; ring
end OneQubitMagic
end Distillation
end QEC
end
end

set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.OneQubitMagic
open Semantics Semantics.Qubit
namespace QEC.Distillation.OneQubitMagic
theorem _root_.solution :
    hResourceTransport.conjDensity hMagicState =
      phaseStateDensity (-Real.pi / 4) := by
  rw [hMagicState_eq_sourceHDensity]
  apply densityOperator_ext_toOperator
  rw [UnitaryTransport.conjDensity_toOperator, sourceHDensity_toOperator,
    QuditSubsystem.conjOperator_rankOne, hResourceTransport_sourceHState,
    phaseStateDensity_toOperator]
  exact rankOne_global_phase (phaseAmplitude (Real.pi / 8))
    (phaseState (-Real.pi / 4)) (phaseAmplitude_mul_conj (Real.pi / 8))
end QEC.Distillation.OneQubitMagic
