-- Prove2me | solution 1 for QEC.Semantics.DensityOperator.supportedOn_projector_comp_toOperator_comp_projector_eq_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T09:58:49.406218+00:00
-- url     : https://prove2.me/submissions/d1d66364-c98c-4160-a283-cc005bc1a7c7

import Definitions.hex_6d.hex_0b.Def_QEC_Semantics_Core_Definitions
import Definitions.hex_f9.hex_60.Def_QEC_Semantics_ErrorCorrection_CodeSupport
import Theorems.hex_66.hex_69.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_toOperator
import Theorems.hex_15.hex_1b.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_apply
import Theorems.hex_6f.hex_77.Thm_QEC_Semantics_DensityOperator_supportedOn_projector_comp_eq_self
import Theorems.hex_df.hex_ae.Thm_QEC_Semantics_DensityOperator_supportedOn_comp_projector_eq_self
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator


attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_toOperator
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_apply

set_option autoImplicit false
universe u
open QEC
open QEC.Semantics
open scoped ComplexOrder
noncomputable section
open QEC.Semantics.DensityOperator
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace Complex H]
    [FiniteQuantumSystem H]
namespace QEC.Semantics.DensityOperator
theorem _root_.solution
    (C : QuantumCode H) (rho : DensityOperator H) (hρ : SupportedOn C rho) :
    C.projector.comp (rho.toOperator.comp C.projector) = rho.toOperator := by
  ext v
  have hleft := congrArg (fun A : Operator H => A (C.projector v))
    (supportedOn_projector_comp_eq_self C rho hρ)
  have hright := congrArg (fun A : Operator H => A v)
    (supportedOn_comp_projector_eq_self C rho hρ)
  exact hleft.trans hright
end QEC.Semantics.DensityOperator
