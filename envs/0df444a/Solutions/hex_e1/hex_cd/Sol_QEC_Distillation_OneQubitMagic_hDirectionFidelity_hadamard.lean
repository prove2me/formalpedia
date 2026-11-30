-- Prove2me | solution 1 for QEC.Distillation.OneQubitMagic.hDirectionFidelity_hadamard
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T14:02:56.576519+00:00
-- url     : https://prove2.me/submissions/a4035c67-928a-468c-909c-ed2a6390cfd3

import Definitions.hex_fa.hex_4b.Def_QEC_Distillation_Universality_OneQubitClifford
import Definitions.hex_a9.hex_c5.Def_QEC_Distillation_Universality_OneQubitMagicState
import Theorems.hex_86.hex_10.Thm_QEC_Distillation_OneQubitMagic_hadamard_conj_hProjector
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
    (rho : DensityOperator QubitSpace) (d : HDirection) :
    hDirectionFidelity (hadamardTransport.conjDensity rho)
        (hadamardClifford • d) =
      hDirectionFidelity rho d := by
  simpa only [hDirectionFidelity, hadamard_conj_hProjector] using
    projectionFidelity_conjDensity hadamardTransport (hProjector d) rho
end QEC.Distillation.OneQubitMagic
