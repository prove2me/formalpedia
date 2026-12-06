-- Prove2me | Theorems.hex_02.hex_e0.Thm_GlobalTheory_HoweR_exists_unitOn_diag_bounded
-- name    : GlobalTheory.HoweR.exists_unitOn_diag_bounded
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:45:55.637587+00:00
-- url     : https://prove2.me/theorems/02e09ef2-261e-5896-9b89-a3c5addab430
-- title:
--   Howe R: exists unit On diag bounded
-- statement:
--   The Howe R construction uses the exists unit On diag bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryPieceBoundedWeightsOfQuadratic.lean#L28-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryPieceBoundedWeightsOfQuadratic.lean#L28-L102

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_d5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymNegTSwap
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockDiagonalFibreCasimirCommuteSameBlockUnitStatement
import Definitions.hex_1d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockDiagonalFibreCasimirEigenNonnegRealUnitaryStatement
import Definitions.hex_26.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUnitaryDiagonalLeOfEigenvalueBoundStatement
import Definitions.hex_fd.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockDiagonalEigenvalueLeOfCasimirNearMinStatement
import Definitions.hex_29.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockUnitaryFiniteSubspaceOfLeStableStatement
import Definitions.hex_c9.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryPieceBoundedWeightsOfQuadratic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
open GlobalTheory GlobalTheory.HoweR

theorem GlobalTheory.HoweR.exists_unitOn_diag_bounded : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (s : ι → Bool) (α β α' β' : ℂ), ∃ R : ℝ,
    ∀ (M : Type) [AddCommGroup M] [Module ℂ M] (F : ι → ι → Module.End ℂ M), Nontrivial M → IsGl F →
    (∀ a b, qop F α β a b = 0) → (∀ a b, qop (negT F) α' β' a b = 0) → LocU s F →
    ∃ U : Submodule ℂ M, U ≠ ⊥ ∧ UnitOn s F U ∧ ∀ a, ∀ u ∈ U, u ≠ 0 → ∀ m : ℂ, F a a u = m • u → |m.re| ≤ R := by sorry
