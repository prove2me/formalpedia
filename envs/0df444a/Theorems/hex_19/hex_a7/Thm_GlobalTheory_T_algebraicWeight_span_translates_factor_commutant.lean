-- Prove2me | Theorems.hex_19.hex_a7.Thm_GlobalTheory_T_algebraicWeight_span_translates_factor_commutant
-- name    : GlobalTheory.T.algebraicWeight_span_translates_factor_commutant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T17:34:24.738965+00:00
-- url     : https://prove2.me/theorems/19a74419-7778-4728-acee-b461f75a3c0e
-- title:
--   T: algebraic Weight span translates factor commutant
-- statement:
--   The T construction uses the algebraic Weight span translates factor commutant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AlgebraicWeightSpanTranslatesFactorCommutantStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AlgebraicWeightSpanTranslatesFactorCommutantStatement.lean#L9-L10

import Mathlib
import Definitions.hex_bd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicWeightSpanTranslatesFactorCommutant
import Mathlib
import Definitions.hex_00.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjugateNeSelf
import Definitions.hex_23.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicWeightPolyMatrixMultiplicativeStatement
import Definitions.hex_78.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRationalPointOrbitAlgebraicWeightStatement
import Definitions.hex_84.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicWeightSpanTranslatesFactorCommutantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP NumberField GlobalTheory.AlgWtHW
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.algebraicWeight_span_translates_factor_commutant : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (a : AlgWt L n) (ι : Type) [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ a.W) (P : ι → ι → MvPolynomial ((L →+* ℂ) × Fin n × Fin n) ℂ), Agrees a b P → ∀ (τ : L →+* ℂ) (v : ι → ℂ), v ≠ 0 → ∀ w : ι → ℂ, w ∈ Submodule.span ℂ {x | ∃ (B : GL (Fin n) ℂ) (M : Matrix ι ι ℂ), (∀ A : GL (Fin n) ℂ, M * evM P (evPt τ A) = evM P (evPt τ A) * M) ∧ x = evM P (evPt τ B) *ᵥ (M *ᵥ v)} := by sorry
