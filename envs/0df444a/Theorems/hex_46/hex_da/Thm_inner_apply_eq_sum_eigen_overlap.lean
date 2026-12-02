-- Prove2me | Theorems.hex_46.hex_da.Thm_inner_apply_eq_sum_eigen_overlap
-- name    : inner_apply_eq_sum_eigen_overlap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:44:08.011705+00:00
-- url     : https://prove2.me/theorems/46da4d08-5efd-51db-859d-44857550703b
-- title:
--   inner apply eq sum eigen overlap: inner apply eq sum eigen overlap
-- statement:
--   The inner apply eq sum eigen overlap construction uses the inner apply eq sum eigen overlap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/YoungInequalityLinear.lean#L206-L242
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/YoungInequalityLinear.lean#L206-L242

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

theorem inner_apply_eq_sum_eigen_overlap {ℋ : Type u} [Qudit ℋ]
    (X : L ℋ) (hX : X.IsPositive)
    (bY : OrthonormalBasis (Fin (Module.finrank ℂ ℋ)) ℂ ℋ)
    (j : Fin (Module.finrank ℂ ℋ)) :
    inner ℂ (bY j) (X (bY j))
      = ∑ i : Fin (Module.finrank ℂ ℋ),
          ((hX.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl i : ℝ) : ℂ)
            * Complex.normSq (inner ℂ
                (hX.isSymmetric.eigenvectorBasis (n := Module.finrank ℂ ℋ) rfl i) (bY j)) := by sorry
