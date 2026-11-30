-- Prove2me | solution 1 for QEC.Distillation.OneQubitMagic.tDirectionFidelity_hadamard
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T14:02:31.0192+00:00
-- url     : https://prove2.me/submissions/62b42cf0-0f6e-458c-bd27-c7f3fb3e44cc

import Definitions.hex_fa.hex_4b.Def_QEC_Distillation_Universality_OneQubitClifford
import Definitions.hex_a9.hex_c5.Def_QEC_Distillation_Universality_OneQubitMagicState
import Theorems.hex_75.hex_4c.Thm_QEC_Distillation_OneQubitMagic_hadamard_conj_tProjector
import Theorems.hex_40.hex_8d.Thm_QEC_Distillation_OneQubitMagic_projectionFidelity_conjDensity
import Theorems.hex_7a.hex_6d.Thm_QEC_Distillation_OneQubitMagic_hadamard_conj_one
import Theorems.hex_bd.hex_69.Thm_QEC_Distillation_OneQubitMagic_phase_conj_one
import Theorems.hex_55.hex_bb.Thm_QEC_Semantics_Qubit_localXSupport_apply
import Theorems.hex_b3.hex_00.Thm_QEC_Semantics_Qubit_localZSupport_apply
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
attribute [local simp] QEC.Distillation.OneQubitMagic.hadamard_conj_one
attribute [local simp] QEC.Distillation.OneQubitMagic.phase_conj_one
attribute [local simp] QEC.Semantics.Qubit.localXSupport_apply
attribute [local simp] QEC.Semantics.Qubit.localZSupport_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator



set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.OneQubitMagic
open Semantics Semantics.Qubit
namespace QEC.Distillation.OneQubitMagic
theorem _root_.solution
    (rho : DensityOperator QubitSpace) (d : TDirection) :
    tDirectionFidelity (hadamardTransport.conjDensity rho)
        (hadamardClifford • d) =
      tDirectionFidelity rho d := by
  simpa only [tDirectionFidelity, hadamard_conj_tProjector] using
    projectionFidelity_conjDensity hadamardTransport (tProjector d) rho
end QEC.Distillation.OneQubitMagic
