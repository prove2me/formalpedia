-- Prove2me | solution 1 for QEC.Semantics.DensityOperator.tensorSwap_conj_spectralPurification
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:57:24.272945+00:00
-- url     : https://prove2.me/submissions/e4de7999-3f6a-4f01-ba99-fbc3af4fd00a

import Definitions.hex_55.hex_cb.Def_QEC_Semantics_Entropy_FiniteDimensional
import Definitions.hex_99.hex_6c.Def_QEC_Semantics_ErrorCorrection_QuditSubsystem
import Definitions.hex_b2.hex_e9.Def_QEC_Semantics_Entropy_Purification
import Theorems.hex_eb.hex_ff.Thm_QEC_Semantics_DensityOperator_ext_toOperator
import Theorems.hex_64.hex_fa.Thm_QEC_Semantics_DensityOperator_tensorSwap_spectralPurificationVector
import Theorems.hex_d4.hex_69.Thm_QEC_Semantics_QuditSubsystem_conjOperator_rankOne
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator



set_option autoImplicit false
universe u
open QEC
open QEC.Semantics
open scoped BigOperators ComplexOrder TensorProduct
noncomputable section
open QEC.Semantics.DensityOperator
variable {H : Type u}
variable [NormedAddCommGroup H] [InnerProductSpace Complex H] [FiniteQuantumSystem H]
namespace QEC.Semantics.DensityOperator
theorem _root_.solution (rho : DensityOperator H) :
    (tensorSwap H H).conjDensity (spectralPurification rho) = spectralPurification rho := by
  apply ext_toOperator
  rw [UnitaryTransport.conjDensity_toOperator, spectralPurification,
    pureDensity_toOperator, QuditSubsystem.conjOperator_rankOne,
    tensorSwap_spectralPurificationVector]
end QEC.Semantics.DensityOperator
