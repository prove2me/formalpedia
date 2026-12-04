-- Prove2me | Theorems.hex_17.hex_e2.Thm_GlobalTheory_T_schurPolynomial_padZeros_eq_jacobiTrudiDeterminant
-- name    : GlobalTheory.T.schurPolynomial_padZeros_eq_jacobiTrudiDeterminant
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:59:36.322471+00:00
-- url     : https://prove2.me/theorems/17e21b8e-3f68-57df-80dd-b77ed0fa985a
-- title:
--   T: schur Polynomial pad Zeros eq jacobi Trudi Determinant
-- statement:
--   The T construction uses the schur Polynomial pad Zeros eq jacobi Trudi Determinant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurPolynomialPadZerosEqJacobiTrudiDeterminantStatement.lean#L5-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurPolynomialPadZerosEqJacobiTrudiDeterminantStatement.lean#L5-L7

import Mathlib
import Definitions.hex_dc.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurPolynomialPadZerosEqJacobiTrudiDeterminant
import Definitions.hex_07.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurEqJtDet
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurPolynomialPadZerosEqJacobiTrudiDeterminantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.schurPolynomial_padZeros_eq_jacobiTrudiDeterminant : ∀ {m n : ℕ} (hmn : m ≤ n) (l : Fin m → ℕ),
    GlobalTheory.JSW.schur n (GlobalTheory.JSW.padTo hmn l) = GlobalTheory.JSW.jtDet m (fun k => MvPolynomial.hsymm (Fin n) ℤ k) l := by sorry
