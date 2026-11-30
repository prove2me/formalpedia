-- Prove2me | solution 1 for QEC.Semantics.ThermalEncoding.PauliLikePair.thermalEncoding_eq_mul_encodedObservable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T20:03:04.283474+00:00
-- url     : https://prove2.me/submissions/a4f83263-2ab3-4b2e-b49c-4173ef5a903f

import Definitions.hex_dc.hex_b1.Def_QEC_Semantics_Channels_Core
import Definitions.hex_b2.hex_e9.Def_QEC_Semantics_Entropy_Purification
import Definitions.hex_67.hex_d7.Def_QEC_Semantics_Channels_Kraus
import Definitions.hex_e1.hex_45.Def_QEC_Semantics_Core_Qubit
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_92.hex_50.Def_QEC_Semantics_Dynamics_ThermalEncoding
import Theorems.hex_d3.hex_db.Thm_QEC_Semantics_ThermalEncoding_PauliLikePair_thermalEncoding_apply
import Theorems.hex_b0.hex_fb.Thm_QEC_Semantics_ThermalEncoding_PauliLikePair_thermalReferenceState_toOperator
import Theorems.hex_34.hex_06.Thm_QEC_Semantics_DensityOperator_tensorDensity_toOperator
import Theorems.hex_9b.hex_1a.Thm_QEC_Semantics_QuantumChannel_comp_apply
import Theorems.hex_e5.hex_80.Thm_QEC_Semantics_QuantumChannel_id_apply
import Theorems.hex_55.hex_bb.Thm_QEC_Semantics_Qubit_localXSupport_apply
import Theorems.hex_b3.hex_00.Thm_QEC_Semantics_Qubit_localZSupport_apply
import Theorems.hex_a9.hex_33.Thm_QEC_Semantics_QuditSubsystem_additionalRetainedFactorSwap_apply_tmul
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] QEC.Semantics.DensityOperator.tensorDensity_toOperator
attribute [local simp] QEC.Semantics.QuantumChannel.comp_apply
attribute [local simp] QEC.Semantics.QuantumChannel.id_apply
attribute [local simp] QEC.Semantics.Qubit.localXSupport_apply
attribute [local simp] QEC.Semantics.Qubit.localZSupport_apply
attribute [local simp] QEC.Semantics.QuditSubsystem.additionalRetainedFactorSwap_apply_tmul
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator


section
noncomputable section
namespace QEC
namespace Semantics
namespace ThermalEncoding
open Classical
open scoped BigOperators ComplexOrder TensorProduct
variable {H : Type}
variable [NormedAddCommGroup H] [InnerProductSpace Complex H] [FiniteQuantumSystem H]
namespace DensityOperator
end DensityOperator
namespace PauliLikePair
variable (P : PauliLikePair H)
end PauliLikePair
section Preparation
variable {K : Type}
variable [NormedAddCommGroup K] [InnerProductSpace Complex K] [FiniteQuantumSystem K]
end Preparation
namespace PauliLikePair
variable (P : PauliLikePair H)
section Gibbs
variable [Nontrivial P.AuxiliarySpace]
end Gibbs
private theorem reference_tensor_mul_encoded
    (sigma : DensityOperator P.AuxiliarySpace)
    (eta : DensityOperator Qubit.QubitSpace) :
    TensorProduct.map ((2 : Complex)⁻¹ • (1 : Operator Qubit.QubitSpace))
        sigma.toOperator *
      TensorProduct.map ((2 : Complex) • eta.toOperator)
        (1 : Operator P.AuxiliarySpace) =
      TensorProduct.map eta.toOperator sigma.toOperator := by
  rw [← TensorProduct.map_mul]
  congr 1
  · apply LinearMap.ext
    intro q
    simp
end PauliLikePair
end ThermalEncoding
end Semantics
end QEC
end
end

set_option autoImplicit false
noncomputable section
open QEC
open QEC.Semantics
open QEC.Semantics.ThermalEncoding
open Classical
open scoped BigOperators ComplexOrder TensorProduct
variable {H : Type}
variable [NormedAddCommGroup H] [InnerProductSpace Complex H] [FiniteQuantumSystem H]
open QEC.Semantics.ThermalEncoding.PauliLikePair
variable (P : PauliLikePair H)
namespace QEC.Semantics.ThermalEncoding.PauliLikePair
theorem _root_.solution
    (sigma : DensityOperator P.AuxiliarySpace)
    (eta : DensityOperator Qubit.QubitSpace) :
    P.thermalEncoding sigma eta.toOperator =
      (P.thermalReferenceState sigma).toOperator * P.encodedObservable eta := by
  rw [P.thermalEncoding_apply, encodedObservable,
    P.thermalReferenceState_toOperator, ← P.factorization.conjOperator_mul,
    reference_tensor_mul_encoded]
end QEC.Semantics.ThermalEncoding.PauliLikePair
