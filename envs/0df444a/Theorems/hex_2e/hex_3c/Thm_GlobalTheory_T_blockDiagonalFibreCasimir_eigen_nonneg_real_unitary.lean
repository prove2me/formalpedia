-- Prove2me | Theorems.hex_2e.hex_3c.Thm_GlobalTheory_T_blockDiagonalFibreCasimir_eigen_nonneg_real_unitary
-- name    : GlobalTheory.T.blockDiagonalFibreCasimir_eigen_nonneg_real_unitary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:57:18.571938+00:00
-- url     : https://prove2.me/theorems/2e3c491f-885e-5741-9c05-1dc9a3ab2471
-- title:
--   T: block Diagonal Fibre Casimir eigen nonneg real unitary
-- statement:
--   The T construction uses the block Diagonal Fibre Casimir eigen nonneg real unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockDiagonalFibreCasimirEigenNonnegRealUnitaryStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockDiagonalFibreCasimirEigenNonnegRealUnitaryStatement.lean#L7-L8

import Mathlib
import Definitions.hex_69.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockDiagonalFibreCasimirEigenNonnegRealUnitary
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_1d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockDiagonalFibreCasimirEigenNonnegRealUnitaryStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.blockDiagonalFibreCasimir_eigen_nonneg_real_unitary : ∀ (ι M : Type) [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module ℂ M] (s : ι → Bool) (F : ι → ι → Module.End ℂ M), ∀ U, UnitOn s F U → (∀ (c : ℂ), ∀ v ∈ U, v ≠ 0 → cas s F v = c • v → c.im = 0 ∧ 0 ≤ c.re) ∧ (U ≠ ⊥ → ∃ (ω : ℝ) (v : M), v ∈ U ∧ v ≠ 0 ∧ cas s F v = (ω : ℂ) • v) := by sorry
