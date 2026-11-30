-- Prove2me | solution 1 for QEC.Semantics.ThermalEncoding.PauliLikePair.thermalEncoding_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T12:01:27.21622+00:00
-- url     : https://prove2.me/submissions/da9dfa56-9f42-4353-983f-33d6f18e65a2

import Definitions.hex_dc.hex_b1.Def_QEC_Semantics_Channels_Core
import Definitions.hex_b2.hex_e9.Def_QEC_Semantics_Entropy_Purification
import Definitions.hex_67.hex_d7.Def_QEC_Semantics_Channels_Kraus
import Definitions.hex_e1.hex_45.Def_QEC_Semantics_Core_Qubit
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_92.hex_50.Def_QEC_Semantics_Dynamics_ThermalEncoding
import Theorems.hex_f9.hex_c9.Thm_QEC_Semantics_ThermalEncoding_prepareRight_apply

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
    (sigma : DensityOperator P.AuxiliarySpace) (A : Operator Qubit.QubitSpace) :
    P.thermalEncoding sigma A =
      P.factorization.conjOperator (TensorProduct.map A sigma.toOperator) := by
  change P.factorization.conjOperator
    (prepareRight Qubit.QubitSpace P.AuxiliarySpace sigma A) = _
  rw [prepareRight_apply]
end QEC.Semantics.ThermalEncoding.PauliLikePair
