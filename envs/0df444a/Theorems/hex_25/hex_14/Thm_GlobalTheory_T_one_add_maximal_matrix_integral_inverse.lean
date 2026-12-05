-- Prove2me | Theorems.hex_25.hex_14.Thm_GlobalTheory_T_one_add_maximal_matrix_integral_inverse
-- name    : GlobalTheory.T.one_add_maximal_matrix_integral_inverse
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:37:22.209155+00:00
-- url     : https://prove2.me/theorems/25141847-4e20-5165-9d40-16fb26e446cb
-- title:
--   T: one add maximal matrix integral inverse
-- statement:
--   The T construction uses the one add maximal matrix integral inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OneAddMaximalMatrixIntegralInverseStatement.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OneAddMaximalMatrixIntegralInverseStatement.lean#L9-L11

import Mathlib
import Definitions.hex_c5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OneAddMaximalMatrixIntegralInverse
import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_a0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Gam0
import Definitions.hex_09.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OneAddMaximalMatrixIntegralInverseStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.one_add_maximal_matrix_integral_inverse : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] (n : ℕ) (X : Matrix (Fin n) (Fin n) L), (∀ i j, Valued.v (X i j) < 1) →
  ∃ k : GL (Fin n) L, (k : Matrix (Fin n) (Fin n) L) = 1 + X ∧ ∀ i j, ((k⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j ∈ Formalism.UG.intL L := by sorry
