-- Prove2me | solution 1 for QEC.Semantics.DensityOperator.leftMarginal_spectralPurification
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:59:49.915498+00:00
-- url     : https://prove2.me/submissions/5a01a8b2-a313-4011-bb81-5abe98c7b136

import Definitions.hex_55.hex_cb.Def_QEC_Semantics_Entropy_FiniteDimensional
import Definitions.hex_99.hex_6c.Def_QEC_Semantics_ErrorCorrection_QuditSubsystem
import Definitions.hex_b2.hex_e9.Def_QEC_Semantics_Entropy_Purification
import Theorems.hex_d9.hex_8b.Thm_QEC_Semantics_DensityOperator_rightMarginal_spectralPurification
import Theorems.hex_d4.hex_ea.Thm_QEC_Semantics_DensityOperator_tensorSwap_conj_spectralPurification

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
    (leftMarginal (spectralPurification rho)).toOperator = rho.toOperator := by
  rw [leftMarginal, tensorSwap_conj_spectralPurification]
  exact rightMarginal_spectralPurification rho
end QEC.Semantics.DensityOperator
