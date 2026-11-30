-- Prove2me | solution 1 for QEC.Semantics.ThermalEncoding.PauliLikePair.conj_tensorPauliZ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T12:00:17.122871+00:00
-- url     : https://prove2.me/submissions/9025c266-dff2-4b30-8c46-d835abf6ba77

import Definitions.hex_dc.hex_b1.Def_QEC_Semantics_Channels_Core
import Definitions.hex_b2.hex_e9.Def_QEC_Semantics_Entropy_Purification
import Definitions.hex_67.hex_d7.Def_QEC_Semantics_Channels_Kraus
import Definitions.hex_e1.hex_45.Def_QEC_Semantics_Core_Qubit
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_92.hex_50.Def_QEC_Semantics_Dynamics_ThermalEncoding
import Theorems.hex_47.hex_90.Thm_QEC_Semantics_ThermalEncoding_PauliLikePair_factorization_intertwines_z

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
theorem _root_.solution :
    P.factorization.conjOperator P.tensorPauliZ = P.z := by
  apply LinearMap.ext
  intro h
  rw [UnitaryTransport.conjOperator_apply]
  exact (P.factorization_intertwines_z
    (P.factorization.toLinearEquiv.symm h)).trans
      (congrArg P.z (P.factorization.toLinearEquiv.apply_symm_apply h))
end QEC.Semantics.ThermalEncoding.PauliLikePair
