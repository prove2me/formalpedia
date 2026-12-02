-- Prove2me | Theorems.hex_25.hex_10.Thm_tr_eq_matrix_trace_orthonormal
-- name    : tr_eq_matrix_trace_orthonormal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:41:04.652425+00:00
-- url     : https://prove2.me/theorems/2510f084-5a05-5521-a2d1-c66bf0ac97db
-- title:
--   tr eq matrix trace orthonormal: tr eq matrix trace orthonormal
-- statement:
--   The tr eq matrix trace orthonormal construction uses the tr eq matrix trace orthonormal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/YoungInequalityLinear.lean#L117-L121
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/YoungInequalityLinear.lean#L117-L121

import Definitions.hex_dd.hex_8f.Def_Quantum_QuantumMechanics_QuantumChannelCore
import Definitions.hex_0b.hex_06.Def_Quantum_QuantumMechanics_OperatorInstancesProbe
import Mathlib.Analysis.CStarAlgebra.Matrix
import Definitions.hex_5f.hex_b4.Def_Quantum_QuantumEntropy_YoungInequalityLinear
set_option autoImplicit true
open QuantumState
open scoped ComplexOrder
open scoped MatrixOrder
open scoped Matrix.Norms.L2Operator
universe u
attribute [local instance] matrixStarRingOfRing
attribute [local instance] matrixNonnegSpectrumClassOfRing

theorem tr_eq_matrix_trace_orthonormal {ℋ : Type u} [Qudit ℋ]
    (b : OrthonormalBasis (Fin (Module.finrank ℂ ℋ)) ℂ ℋ) (T : L ℋ) :
    Tr T = Matrix.trace (LinearMap.toMatrixOrthonormal b T) := by sorry
