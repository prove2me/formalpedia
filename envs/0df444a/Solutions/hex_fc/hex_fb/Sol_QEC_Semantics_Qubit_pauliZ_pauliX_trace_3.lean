-- Prove2me | solution 3 for QEC.Semantics.Qubit.pauliZ_pauliX_trace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T19:56:47.605431+00:00
-- url     : https://prove2.me/submissions/615d1b66-174f-45d4-a066-092dc0efb87f

import Definitions.hex_6d.hex_0b.Def_QEC_Semantics_Core_Definitions
import Definitions.hex_e1.hex_45.Def_QEC_Semantics_Core_Qubit
import Theorems.hex_13.hex_a1.Thm_QEC_Semantics_Qubit_pauliZ_pauliX
import Theorems.hex_6d.hex_ba.Thm_QEC_Semantics_Qubit_pauliY_trace
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator



set_option autoImplicit false
noncomputable section
open QEC
open QEC.Semantics
open QEC.Semantics.Qubit
open Classical
open scoped BigOperators ComplexOrder
universe u
namespace QEC.Semantics.Qubit
theorem _root_.solution :
    LinearMap.trace Complex QubitSpace (pauliZ * pauliX) = 0 := by
  rw [pauliZ_pauliX]
  simp [pauliY_trace]
end QEC.Semantics.Qubit
