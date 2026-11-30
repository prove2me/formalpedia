-- Prove2me | Theorems.hex_27.hex_77.Thm_GlobalTheory_T_exists_leftInvariantPoly_separating_coset
-- name    : GlobalTheory.T.exists_leftInvariantPoly_separating_coset
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:39:12.222391+00:00
-- url     : https://prove2.me/theorems/2777cd9b-dd90-4041-8332-d2e8cca4e09c
-- title:
--   T: exists left Invariant Poly separating coset
-- statement:
--   The T construction uses the exists left Invariant Poly separating coset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsLeftInvariantPolySeparatingCosetStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsLeftInvariantPolySeparatingCosetStatement.lean#L7-L8

import Mathlib
import Definitions.hex_5c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsLeftInvariantPolySeparatingCoset
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_88.hex_02.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsLeftInvariantPolySeparatingCosetStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_leftInvariantPoly_separating_coset : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)) (Rey : MvPolynomial (ι × ι) ℂ →ₗ[ℂ] MvPolynomial (ι × ι) ℂ), IsQGroup Γ → IsReynolds Γ Rey → ∀ y : Matrix ι ι ℂ, y.det = 1 → y ∉ Γ → ∃ f, IsInv Γ f ∧ evC f 1 ≠ evC f y := by sorry
